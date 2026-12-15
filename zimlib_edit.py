#!/usr/bin/env python3
"""Full-screen editor for a kiwix library.xml file.

Usage: zimlib_edit.py [--map LOCAL=STORED] [LIBRARY_XML] [ZIM_DIR]

Finds ZIM files that are not in the library, library entries whose file is
gone, and lets you edit or remove entries. Nothing is written until you confirm
a summary of the changes, and the original file is backed up first.
"""

import argparse
import base64
import curses
import locale
import lzma
import os
import re
import stat
import struct
import sys
import tempfile
import unicodedata
import uuid
import xml.etree.ElementTree as ET
from collections import Counter
from datetime import date, datetime
from xml.parsers import expat

try:
    from compression import zstd
except ImportError:
    sys.exit("zimlib_edit needs Python 3.14 or newer (for compression.zstd).")

# Do not import readline: its SIGWINCH handler stops curses noticing resizes.

# Attribute order used by kiwix-manage.
ATTRS = ["id", "path", "title", "description", "language", "creator",
         "publisher", "name", "flavour", "tags", "faviconMimeType", "favicon",
         "date", "articleCount", "mediaCount", "size"]
EDITABLE = ["title", "description", "language", "creator", "publisher", "name",
            "flavour", "tags", "date", "path"]
REQUIRED = {"title", "path"}
LIBRARY_VERSION = "20110515"

# Characters that XML 1.0 cannot represent at all.
XML_ILLEGAL = re.compile("[^\t\n\r\x20-퟿-�\U00010000-\U0010ffff]")


# --------------------------------------------------------------------------
# ZIM reader
# --------------------------------------------------------------------------

class ZimError(Exception):
    """The file is not a ZIM file we can read."""


class Zim:
    """Reads the header, metadata and counts of a ZIM file by seeking."""

    MAGIC = 0x044D495A
    REDIRECT = 0xFFFF
    MAX_BLOB = 64 << 20
    MAX_PATH = 1 << 16
    CHUNK = 1 << 16

    def __init__(self, path):
        self.path = path
        try:
            self._f = open(path, "rb")
        except (OSError, ValueError) as e:  # ValueError: unencodable name
            raise ZimError(getattr(e, "strerror", None) or str(e)) from e
        try:
            self._read_header()
        except BaseException:
            self._f.close()
            raise

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self._f.close()

    def _read_header(self):
        self.filesize = os.fstat(self._f.fileno()).st_size
        (magic, major, self.minor, uid, self.entry_count, self.cluster_count,
         self.path_ptr_pos, _title_pos, self.cluster_ptr_pos, self.mime_pos,
         ) = struct.unpack("<IHH16sIIQQQQ", self._read(0, 64))
        if magic != self.MAGIC:
            raise ZimError("not a ZIM file")
        if major not in (5, 6):
            raise ZimError(f"unsupported ZIM version {major}")
        self.id = str(uuid.UUID(bytes=uid))
        self._mimes = None
        self._clusters = {}

    def _read(self, offset, size, exact=True):
        try:
            self._f.seek(offset)
            data = self._f.read(size)
        except (OSError, OverflowError, ValueError) as e:
            raise ZimError(f"read failed: {e}") from e
        if exact and len(data) != size:
            raise ZimError("file is truncated or corrupt")
        return data

    def _cstring(self, offset):
        data = b""
        while len(data) < self.MAX_PATH:
            chunk = self._read(offset + len(data), 512, exact=False)
            data += chunk
            if b"\0" in chunk:
                return data.split(b"\0", 1)[0]
            if not chunk:
                break
        raise ZimError("unterminated string")

    def _mime(self, index):
        if self._mimes is None:
            self._mimes, pos = [], self.mime_pos
            while raw := self._cstring(pos):
                self._mimes.append(raw.decode("utf-8", "replace"))
                pos += len(raw) + 1
        return self._mimes[index] if index < len(self._mimes) else ""

    def _dirent(self, index):
        """Return (namespace, path, mime index, cluster or target, blob)."""
        if index >= self.entry_count:
            raise ZimError("entry index out of range")
        pos, = struct.unpack("<Q", self._read(self.path_ptr_pos + 8 * index, 8))
        mime, _, ns, _, first = struct.unpack("<HBcII", self._read(pos, 12))
        if mime == self.REDIRECT:
            return ns, self._cstring(pos + 12), mime, first, 0
        if mime in (0xFFFE, 0xFFFD):  # obsolete link target / deleted entry
            return ns, self._cstring(pos + 8), mime, 0, 0
        blob, = struct.unpack("<I", self._read(pos + 12, 4))
        return ns, self._cstring(pos + 16), mime, first, blob

    def _lower_bound(self, ns, path=b""):
        lo, hi = 0, self.entry_count
        while lo < hi:
            mid = (lo + hi) // 2
            if self._dirent(mid)[:2] < (ns, path):
                lo = mid + 1
            else:
                hi = mid
        return lo

    def _find(self, ns, path):
        """Return the final (non redirect) dirent for ns/path, or None."""
        key = (ns.encode(), path.encode())
        index = self._lower_bound(*key)
        if index >= self.entry_count:
            return None
        entry = self._dirent(index)
        if entry[:2] != key:
            return None
        for _ in range(50):
            if entry[2] != self.REDIRECT:
                return entry if entry[2] < 0xFFFD else None
            entry = self._dirent(entry[3])
        raise ZimError("redirect loop")

    def _cluster_reader(self, number):
        """Return (read(offset, size), offset width) for a cluster."""
        if number in self._clusters:
            return self._clusters[number]
        if number >= self.cluster_count:
            raise ZimError("cluster index out of range")
        start, = struct.unpack(
            "<Q", self._read(self.cluster_ptr_pos + 8 * number, 8))
        info = self._read(start, 1)[0]
        width, kind = (8 if info & 0x10 else 4), info & 0x0F
        start += 1

        if kind in (0, 1):
            def read(offset, size):
                return self._read(start + offset, size)
        elif kind in (4, 5):
            decomp = (zstd.ZstdDecompressor() if kind == 5
                      else lzma.LZMADecompressor())
            out, pos = bytearray(), start

            def read(offset, size):
                nonlocal pos
                while len(out) < offset + size:
                    if decomp.eof:
                        raise ZimError("cluster is shorter than expected")
                    data = b""
                    if decomp.needs_input:
                        data = self._read(pos, self.CHUNK, exact=False)
                        pos += len(data)
                        if not data:
                            raise ZimError("file is truncated or corrupt")
                    try:
                        out.extend(decomp.decompress(data, 1 << 20))
                    except (lzma.LZMAError, zstd.ZstdError) as e:
                        raise ZimError(f"bad compressed data: {e}") from e
                return bytes(out[offset:offset + size])
        else:
            raise ZimError(f"unsupported cluster compression {kind}")

        self._clusters[number] = read, width
        return read, width

    def _blob_range(self, entry):
        read, width = self._cluster_reader(entry[3])
        begin, end = struct.unpack("<QQ" if width == 8 else "<II",
                                   read(entry[4] * width, 2 * width))
        if end < begin:
            raise ZimError("bad blob offsets")
        return read, begin, end

    def _data(self, entry):
        read, begin, end = self._blob_range(entry)
        if end - begin > self.MAX_BLOB:
            raise ZimError("metadata is unreasonably large")
        return read(begin, end - begin)

    def metadata(self, name):
        entry = self._find("M", name)
        return self._data(entry).decode("utf-8", "replace") if entry else ""

    def favicon(self):
        """Return (mime type, bytes) of the 48x48 icon, or None."""
        for ns, path in (("M", "Illustration_48x48@1"),
                         ("-", "favicon"), ("-", "favicon.png"),
                         ("I", "favicon"), ("I", "favicon.png")):
            if entry := self._find(ns, path):
                return self._mime(entry[2]), self._data(entry)
        return None

    def _namespace_count(self, ns):
        return (self._lower_bound(bytes([ord(ns) + 1]))
                - self._lower_bound(ns.encode()))

    def counts(self):
        """Return (article count, media count), computed like libzim."""
        has_counter = self._find("M", "Counter") is not None
        counter = parse_counter(self.metadata("Counter"))
        listing = self._find("X", "listing/titleOrdered/v1")
        if listing:
            _, begin, end = self._blob_range(listing)
            articles = (end - begin) // 4
        elif has_counter:
            articles = sum(n for m, n in counter if m.startswith("text/html"))
        else:
            articles = self._namespace_count("C" if self.minor >= 1 else "A")
        if has_counter:
            media = sum(n for m, n in counter
                        if m.startswith(("image/", "video/", "audio/")))
        else:
            media = self._namespace_count("I") + self._namespace_count("J")
        return articles, media


# Unquoted values must not contain quotes: if they could, a quoted value would
# match in two ways and hostile input could make matching take forever.
COUNTER_ITEM = re.compile(
    r'(?:^|;)\s*([\w.+-]+/[^;=]+(?:;[^;=]+=(?:"[^"]*"|[^;="]+))*)'
    r'=([0-9]{1,18})(?=;|$)')
MAX_COUNTER = 1 << 16


def parse_counter(text):
    """Parse 'image/png=5;text/html=3'. MIME parameters may contain = and ;"""
    if len(text) > MAX_COUNTER:
        raise ZimError("Counter metadata is unreasonably large")
    return [(m, int(n)) for m, n in COUNTER_ITEM.findall(text)]


def normalize_tags(text):
    """Add the standard tags kiwix adds when it imports a ZIM file."""
    renames = {"nopic": "_pictures:no", "novid": "_videos:no",
               "nodet": "_details:no", "_ftindex": "_ftindex:yes"}
    tags = [renames.get(t, t) for t in text.split(";") if t]
    for prefix, default in (("_ftindex", "_ftindex:no"),
                            ("_pictures:", "_pictures:yes"),
                            ("_videos:", "_videos:yes"),
                            ("_details:", "_details:yes")):
        if not any(t.startswith(prefix) for t in tags):
            tags.append(default)
    return ";".join(tags)


def read_book(path):
    """Return the library attributes for a ZIM file, without empty ones."""
    with Zim(path) as z:
        articles, media = z.counts()
        icon = z.favicon()
        fallback = os.path.basename(path).replace("_", " ").split(".zim")[0]
        book = {
            "id": z.id,
            "path": path,
            "title": z.metadata("Title") or fallback,
            "description": z.metadata("Description") or z.metadata("Subtitle"),
            "language": z.metadata("Language"),
            "creator": z.metadata("Creator"),
            "publisher": z.metadata("Publisher"),
            "name": z.metadata("Name"),
            "flavour": z.metadata("Flavour"),
            "tags": normalize_tags(z.metadata("Tags")),
            "faviconMimeType": icon[0] if icon else "",
            "favicon": base64.b64encode(icon[1]).decode() if icon else "",
            "date": z.metadata("Date"),
            "articleCount": str(articles or ""),
            "mediaCount": str(media or ""),
            "size": str(z.filesize >> 10 or ""),
        }
    return {k: clean for k, v in book.items()
            if (clean := v if k == "path" else XML_ILLEGAL.sub("", v))}


# --------------------------------------------------------------------------
# Library file
# --------------------------------------------------------------------------

class LibraryError(Exception):
    pass


class GroupError(LibraryError):
    """Saving would change the file's group."""


def is_below(path, folder):
    return os.path.commonpath([path, folder]) == folder


def remap(path, pairs):
    """Swap the longest matching folder prefix; pairs are (from, to)."""
    for old, new in sorted(pairs, key=lambda p: -len(p[0])):
        if is_below(path, old):
            return os.path.normpath(
                os.path.join(new, os.path.relpath(path, old)))
    return path


class Library:
    """library.xml in memory. `books` elements are edited in place.

    `maps` holds (local, stored) folder pairs, for when kiwix-serve sees the
    files at other paths than this machine does.
    """

    def __init__(self, path, maps=()):
        self.maps = list(maps)
        self.path = os.path.abspath(path)
        # Write through a symlink instead of replacing it.
        self.target = os.path.realpath(self.path)
        try:
            with open(self.target, "rb") as f:
                self.raw = f.read()
        except FileNotFoundError:
            self.raw = None
        except OSError as e:
            raise LibraryError(f"cannot read {self.path}: {e.strerror}") from e
        if self.raw is None:
            self.prolog, self.epilog = b"", b"\n"
            self.root = ET.Element("library", version=LIBRARY_VERSION)
            self.root.text = "\n"
        else:
            self._parse()
        self._snapshot()

    def _parse(self):
        # ElementTree drops whatever surrounds the root element, so find its
        # extent and carry the surroundings over verbatim.
        span, depth, encoding = [None, None], 0, None

        def declaration(_version, enc, _standalone):
            nonlocal encoding
            encoding = enc

        def start(_name, _attrs):
            nonlocal depth
            if depth == 0:
                span[0] = parser.CurrentByteIndex
            depth += 1

        def end(_name):
            nonlocal depth
            depth -= 1
            if depth == 0:
                # For <library/> expat already points past the tag.
                span[1] = parser.CurrentByteIndex
                if self.raw.startswith(b"</", span[1]):
                    span[1] = self.raw.index(b">", span[1]) + 1

        if b"\0" in self.raw[:4] or self.raw[:2] in (b"\xff\xfe", b"\xfe\xff"):
            raise LibraryError(f"{self.path}: unsupported encoding UTF-16; "
                               "convert the file to UTF-8 first")
        parser = expat.ParserCreate()
        parser.XmlDeclHandler = declaration
        parser.StartElementHandler = start
        parser.EndElementHandler = end
        try:
            parser.Parse(self.raw, True)
            builder = ET.TreeBuilder(insert_comments=True, insert_pis=True)
            self.root = ET.fromstring(self.raw, ET.XMLParser(target=builder))
        except (expat.ExpatError, ET.ParseError) as e:
            raise LibraryError(f"{self.path} is not valid XML: {e}") from e
        except (LookupError, ValueError) as e:  # raised for exotic encodings
            raise LibraryError(f"{self.path}: unsupported encoding "
                               f"{encoding}: {e}") from e
        encoding = (encoding or "utf-8").lower()
        if encoding not in ("utf-8", "utf8", "us-ascii", "ascii"):
            raise LibraryError(f"{self.path}: unsupported encoding {encoding}")
        if self.root.tag != "library":
            raise LibraryError(f"{self.path} is not a kiwix library "
                               f"(root element is <{self.root.tag}>)")
        self.prolog, self.epilog = self.raw[:span[0]], self.raw[span[1]:]
        if "ascii" in encoding:  # we write UTF-8, so say so
            self.prolog = re.sub(
                rb"""(<\?xml[^>]*?encoding\s*=\s*["'])[^"']+""", rb"\1UTF-8",
                self.prolog, count=1)

    def _snapshot(self):
        self._original = [(b, dict(b.attrib)) for b in self.books]

    @property
    def books(self):
        return self.root.findall("book")

    def to_stored(self, path):
        """The path to write in library.xml for a local file."""
        return remap(path, self.maps)

    def resolve(self, path):
        """The local path of an entry's stored path.

        Relative paths start from the library's folder as kiwix-serve sees it.
        """
        folder = self.to_stored(os.path.dirname(self.path))
        return remap(os.path.normpath(os.path.join(folder, path)),
                     [(stored, local) for local, stored in self.maps])

    def by_id(self, book_id):
        return next((b for b in self.books if b.get("id") == book_id), None)

    def add(self, attrs):
        book, ids = ET.Element("book", attrs), [b.get("id", "") for b in self.books]
        children = list(self.root)
        index = len(children)
        if ids == sorted(ids):  # keep the order kiwix-manage writes
            after = [b for b in self.books if b.get("id", "") > attrs["id"]]
            if after:
                index = children.index(after[0])
        indent = "\n  "
        if index < len(children):
            book.tail = self.root.text or indent
        elif children:
            book.tail = children[-1].tail or "\n"
            children[-1].tail = self.root.text or indent
        else:
            book.tail, self.root.text = "\n", indent
        self.root.insert(index, book)
        return book

    def remove(self, book):
        children = list(self.root)
        index = children.index(book)
        if index == len(children) - 1:  # keep the closing tag's indentation
            if index:
                children[index - 1].tail = book.tail
            else:
                self.root.text = book.tail
        self.root.remove(book)

    @property
    def saved_books(self):
        """Attributes of the entries as they are in the file."""
        return [attrs for _, attrs in self._original]

    def changes(self):
        """Net changes since load: (added, removed, edited).

        added and removed are attribute dicts; edited is (old, new) pairs.
        """
        original = {id(b): old for b, old in self._original}
        current = {id(b): dict(b.attrib) for b in self.books}
        added = [new for key, new in current.items() if key not in original]
        removed, edited = [], []
        for key, old in original.items():
            new = current.get(key)
            if new is None:  # removed and added back counts as an edit
                new = next((a for a in added if a.get("id") == old.get("id")),
                           None)
                if new is None:
                    removed.append(old)
                    continue
                added.remove(new)
            if new != old:
                edited.append((old, new))
        return added, removed, edited

    @property
    def dirty(self):
        return any(self.changes())

    def serialize(self):
        tail, self.root.tail = self.root.tail, None
        try:
            body = ET.tostring(self.root, encoding="unicode").encode("utf-8")
        finally:
            self.root.tail = tail
        data = self.prolog + body + self.epilog
        ET.fromstring(data)  # never write something we could not read back
        return data

    def backup_path(self):
        """Unused, time-stamped backup name, or None for a new library."""
        if self.raw is None:
            return None
        base = f"{self.target}.{datetime.now():%Y-%m-%dT%H%M%S}"
        path, n = f"{base}.bak", 1
        while os.path.lexists(path):
            path, n = f"{base}-{n}.bak", n + 1
        return path

    def save(self, backup, change_group=False):
        """Back up the original to `backup`, then replace it atomically.

        Raises GroupError, with nothing written, if the file's group cannot be
        kept and change_group is not set. Returns a warning or None.
        """
        try:
            data = self.serialize()
        except (ET.ParseError, UnicodeError) as e:
            raise LibraryError(f"changes cannot be stored as XML: {e}") from e
        try:
            with open(self.target, "rb") as f:
                on_disk, info = f.read(), os.fstat(f.fileno())
        except FileNotFoundError:
            on_disk = info = None
        except OSError as e:
            raise LibraryError(f"cannot re-read library: {e}") from e
        if on_disk != self.raw:
            raise LibraryError("the library file was changed by something else "
                               "since it was loaded; not overwriting it")
        mode = stat.S_IMODE(info.st_mode) if info else 0o644
        tmp, warning = None, None
        try:
            fd, tmp = tempfile.mkstemp(dir=os.path.dirname(self.target),
                                       prefix=".library-", suffix=".tmp")
            with os.fdopen(fd, "wb") as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            if info:
                warning = self._keep_owner(tmp, info, change_group)
            os.chmod(tmp, mode)
            if on_disk is not None:
                self._write_backup(backup, on_disk, mode)
            os.replace(tmp, self.target)
            tmp = None
        except OSError as e:
            raise LibraryError(f"save failed, library unchanged: {e}") from e
        finally:
            if tmp:
                os.unlink(tmp)
        self.raw = data
        self._snapshot()
        return warning

    @staticmethod
    def _keep_owner(path, info, change_group):
        """Give path the owner and group in info, as far as permitted."""
        made = os.stat(path)
        if (made.st_uid, made.st_gid) == (info.st_uid, info.st_gid):
            return None
        try:
            os.chown(path, info.st_uid, info.st_gid)
            return None
        except OSError:
            pass
        # Only root can change the owner, but members can set the group.
        try:
            if made.st_gid != info.st_gid:
                os.chown(path, -1, info.st_gid)
        except OSError as e:
            if not change_group:
                raise GroupError("the file's group cannot be kept") from e
            return "the file's owner and group changed"
        return "the file's owner changed to you (its group was kept)"

    @staticmethod
    def _write_backup(path, data, mode):
        try:
            with open(path, "xb") as f:
                f.write(data)
                f.flush()
                os.fsync(f.fileno())
            os.chmod(path, mode)
        except OSError as e:
            raise LibraryError(f"backup failed, nothing saved: {e}") from e


def set_attr(book, key, value):
    """Set or (when empty) delete an attribute, keeping kiwix's order."""
    if not value:
        book.attrib.pop(key, None)
    elif key in book.attrib:
        book.set(key, value)
    else:
        items = {**book.attrib, key: value}
        book.attrib.clear()
        for k in sorted(items, key=lambda k: ATTRS.index(k)
                        if k in ATTRS else len(ATTRS)):
            book.set(k, items[k])


# --------------------------------------------------------------------------
# Directory scan
# --------------------------------------------------------------------------

def real_path(path):
    """os.path.realpath for names the system's encoding may not allow."""
    try:
        return os.path.realpath(path)
    except ValueError:
        return path


def file_state(path):
    """'ok', 'missing' or 'unknown' (e.g. permission denied)."""
    unknown = False
    for candidate in (path, path + "aa"):  # foo.zim may be foo.zimaa, ...ab
        try:
            os.stat(candidate)
            return "ok"
        except (FileNotFoundError, NotADirectoryError):
            pass
        except (OSError, ValueError):  # ValueError: unencodable name
            unknown = True
    return "unknown" if unknown else "missing"


def check_zim(path):
    """Return (uuid, problem); one of them is None."""
    state = file_state(path)
    if state == "missing":
        return None, "file not found"
    if state == "unknown":
        return None, "file cannot be accessed"
    if not os.path.exists(path):
        path += "aa"  # first part of a split ZIM has the header
    if not os.path.isfile(path):
        return None, "path is not a file"
    try:
        with Zim(path) as z:
            return z.id, None
    except ZimError as e:
        return None, f"cannot read ZIM file: {e}"


def scan(top):
    """Return ({path: uuid}, [problem, ...]) for the ZIM files below top."""
    found, problems, seen_dirs, seen_files = {}, [], set(), set()

    def on_error(e):
        problems.append(f"{e.filename}: {e.strerror}")

    for folder, dirs, files in os.walk(top, followlinks=True, onerror=on_error):
        try:
            info = os.stat(folder)
        except OSError as e:  # it disappeared just now
            on_error(e)
            dirs.clear()
            continue
        if (info.st_dev, info.st_ino) in seen_dirs:
            dirs.clear()
            continue
        seen_dirs.add((info.st_dev, info.st_ino))
        dirs.sort()
        for name in sorted(files):
            path = os.path.join(folder, name)
            if name.lower().endswith(".zimaa"):
                problems.append(f"{path}: split ZIM files are not supported")
            if not name.lower().endswith(".zim"):
                continue
            real = os.path.realpath(path)
            if real in seen_files:
                continue
            seen_files.add(real)
            if XML_ILLEGAL.search(path):
                problems.append(f"{path}: name cannot be stored in XML")
                continue
            if not os.path.isfile(path):
                problems.append(f"{path}: not a regular file")
                continue
            try:
                with Zim(path) as z:
                    found[path] = z.id
            except ZimError as e:
                problems.append(f"{path}: {e}")
    return found, problems


class Status:
    """How the library entries and the scanned files relate right now."""

    def __init__(self, library, files):
        self.new, self.moved, self.missing = [], [], []
        self.duplicates, self.unknown = [], []
        self.replaced = []  # subset of gone: another ZIM is at that path
        ids = {real_path(path): zim_id for path, zim_id in files.items()}
        listed, gone, pathless = set(), [], []
        for book in library.books:
            if not book.get("path"):
                pathless.append(book)  # remote entry
                continue
            path = library.resolve(book.get("path"))
            state = file_state(path)
            if state == "missing":
                gone.append(book)
                continue
            if state == "unknown":
                self.unknown.append(book)
            real, book_id = real_path(path), book.get("id")
            if book_id and ids.get(real, book_id) != book_id:
                gone.append(book)
                self.replaced.append(book)
            else:
                listed.add(real)
        relocated, new_ids = set(), set()
        for path, zim_id in files.items():
            if real_path(path) in listed:
                continue
            book = library.by_id(zim_id)
            if book is None and zim_id not in new_ids:
                new_ids.add(zim_id)
                self.new.append(path)
            elif (book is not None and zim_id not in relocated
                  and any(book is b for b in gone + pathless)):
                relocated.add(zim_id)
                self.moved.append((book, path))
            else:
                self.duplicates.append(path)
        self.missing = [b for b in gone
                        if not any(b is m for m, _ in self.moved)]
        self.gone_count = len(gone)


# --------------------------------------------------------------------------
# Full-screen interface
# --------------------------------------------------------------------------

def show(text):
    """Make untrusted text safe for the terminal."""
    return "".join(c if c.isprintable() else "?" for c in str(text))


def cells(char):
    """Number of terminal columns a printable character takes."""
    if unicodedata.combining(char) or unicodedata.category(char) in ("Mn", "Me"):
        return 0
    return 2 if unicodedata.east_asian_width(char) in "WF" else 1


def text_width(text):
    return sum(map(cells, text))


def wrap(text, width, indent="    "):
    """Split text into pieces that fit; nothing is ever cut off."""
    lines, line, used = [], "", 0
    width = max(width, len(indent) + 2)
    for char in text:
        if used + cells(char) > width:
            lines.append(line)
            line, used = indent, len(indent)
        line += char
        used += cells(char)
    return [*lines, line]


def clip(text, width):
    """Shorten text to the given number of columns."""
    if text_width(text) <= width:
        return text
    out, used = "", 0
    for char in text:
        if used + cells(char) > width - 3:
            break
        out += char
        used += cells(char)
    return (out + "...")[:max(width, 0)]


def pad(text, width):
    text = clip(text, width)
    return text + " " * (width - text_width(text))


KEYS = {
    "\n": "enter", "\r": "enter", curses.KEY_ENTER: "enter",
    "\x1b": "esc", curses.KEY_UP: "up", curses.KEY_DOWN: "down",
    curses.KEY_LEFT: "left", curses.KEY_RIGHT: "right",
    curses.KEY_PPAGE: "pgup", curses.KEY_NPAGE: "pgdn",
    curses.KEY_HOME: "home", curses.KEY_END: "end", "\x01": "home", "\x05": "end",
    curses.KEY_BACKSPACE: "backspace", "\x7f": "backspace", "\b": "backspace",
    curses.KEY_DC: "delete", "\x15": "clear", curses.KEY_RESIZE: "resize",
}


class Screen:
    """The few full-screen widgets the application is made of."""

    DETAIL_ROWS = 3

    def __init__(self, win):
        self.win = win
        win.keypad(True)
        self._cursor(0)

    @staticmethod
    def _cursor(visible):
        try:
            curses.curs_set(visible)
        except curses.error:
            pass  # not every terminal can hide it

    def key(self):
        """Return a key name from KEYS, or the character typed."""
        for _ in range(100):
            try:
                key = self.win.get_wch()
            except curses.error:  # interrupted, or the terminal went away
                continue
            if key in KEYS:
                return KEYS[key]
            return key if isinstance(key, str) else "unknown"
        raise EOFError

    def put(self, y, text, style=0, fill=False):
        height, width = self.win.getmaxyx()
        if not 0 <= y < height:
            return
        text = (pad if fill else clip)(show(text), width - 1)
        encoding = getattr(self.win, "encoding", None) or "utf-8"
        text = text.encode(encoding, "replace").decode(encoding)
        try:
            self.win.addstr(y, 0, text, style)
        except curses.error:
            pass  # window shrank while drawing

    def frame(self, title, header, help_text):
        """Draw everything but the body; return the first free row."""
        height, width = self.win.getmaxyx()
        self.win.erase()
        self.put(0, f" zimlib-edit - {title}", curses.A_REVERSE, fill=True)
        lines = [part for line in header for part in wrap(show(line), width - 1)]
        lines = lines[:max(height // 2 - 1, 0)]
        for y, line in enumerate(lines, 1):
            self.put(y, line, curses.A_BOLD if line.startswith("***") else 0)
        self.put(height - 1, " " + help_text, curses.A_REVERSE, fill=True)
        return len(lines) + (2 if lines else 1)

    def busy(self, text):
        self.frame("please wait", [text], "")
        self.win.refresh()

    def list(self, title, header, rows, help_text, details=None, marked=None,
             cursor=0, note=""):
        """Show a list; return (key, cursor) for keys it does not handle.

        With `marked` (a set of row numbers) rows can be marked.
        """
        top = 0
        while True:
            height, width = self.win.getmaxyx()
            start = self.frame(title, header, help_text)
            cursor = max(0, min(cursor, len(rows) - 1))
            end = height - 1
            if details and height >= 16:
                end -= self.DETAIL_ROWS + 1
                if rows:
                    lines = wrap(show(details[cursor]), width - 1)
                    for i, line in enumerate(lines[:self.DETAIL_ROWS]):
                        self.put(end + 1 + i, line)
            if note:
                end -= 1
                self.put(end, note, curses.A_BOLD)
            visible = max(1, end - start)
            top = max(0, min(top, cursor, len(rows) - visible))
            top = max(top, cursor - visible + 1)
            for i in range(top, min(top + visible, len(rows))):
                mark = "" if marked is None else (
                    "[x] " if i in marked else "[ ] ")
                self.put(start + i - top, f" {mark}{rows[i]}",
                         curses.A_REVERSE if i == cursor else 0, fill=True)
            if not rows:
                self.put(start, " (none)")
            self.win.refresh()

            key = self.key()
            if key in ("up", "k"):
                cursor -= 1
            elif key in ("down", "j"):
                cursor += 1
            elif key == "pgup":
                cursor -= visible
            elif key == "pgdn":
                cursor += visible
            elif key == "home":
                cursor = 0
            elif key == "end":
                cursor = len(rows) - 1
            elif key == " " and marked is not None and rows:
                marked ^= {cursor}
                cursor += 1
            elif key == "a" and marked is not None:
                everything = set(range(len(rows)))
                marked ^= everything if marked in (set(), everything) \
                    else everything - marked
            elif key != "resize":
                return ("esc" if key == "q" else key), cursor

    def choose(self, title, header, rows, verb, details=None):
        """Let the user mark rows; return their numbers, [] if cancelled."""
        marked, cursor, note = set(), 0, ""
        while True:
            key, cursor = self.list(
                title, header, rows,
                f"Space mark   a all/none   Enter {verb} marked   Esc cancel",
                details, marked, cursor, note)
            if key == "esc":
                return []
            if key == "enter":
                if marked:
                    return sorted(marked)
                note = "Nothing is marked. Press Space to mark an item."

    def text(self, title, lines, help_text, accept):
        """Show scrollable text until one of the `accept` keys is pressed."""
        top = 0
        while True:
            height, width = self.win.getmaxyx()
            start = self.frame(title, [], help_text)
            wrapped = [p for line in lines for p in wrap(show(line), width - 1)]
            visible = max(1, height - start - 2)
            top = max(0, min(top, len(wrapped) - visible))
            for i, line in enumerate(wrapped[top:top + visible]):
                self.put(start + i, line)
            if len(wrapped) > visible:
                self.put(height - 2, f"-- lines {top + 1}-"
                         f"{min(top + visible, len(wrapped))} of {len(wrapped)}, "
                         "Up/Down/PgUp/PgDn to scroll --", curses.A_BOLD)
            self.win.refresh()
            key = self.key()
            if key.lower() in accept:
                return key.lower()
            top += {"up": -1, "down": 1, "pgup": -visible, "pgdn": visible,
                    "home": -len(wrapped), "end": len(wrapped)}.get(key, 0)

    def message(self, title, lines):
        self.text(title, lines, "Enter continue", ("enter", "esc", "q"))

    def confirm(self, title, lines, action):
        return self.text(title, lines, f"y {action}   n/Esc cancel",
                         ("y", "n", "esc")) == "y"

    def prompt(self, title, header, value="", note=""):
        """Edit one line of text; None if cancelled."""
        value, pos, left = list(value), len(value), 0
        self._cursor(1)
        try:
            while True:
                _, width = self.win.getmaxyx()
                y = self.frame(title, header, "Enter accept   Esc cancel   "
                               "Ctrl-U clear")
                room = max(width - 4, 1)
                left = min(left, pos)
                while left < pos and text_width(
                        "".join(show(c) for c in value[left:pos])) > room - 2:
                    left += 1
                end, used = left, 0
                while end < len(value) and used + cells(show(value[end])) <= room:
                    used += cells(show(value[end]))
                    end += 1
                before = "> " + "".join(show(c) for c in value[left:pos])
                self.put(y, "> " + "".join(show(c) for c in value[left:end]))
                self.put(y + 2, note, curses.A_BOLD)
                try:
                    self.win.move(y, text_width(before))
                except curses.error:
                    pass
                self.win.refresh()

                key = self.key()
                if key == "enter":
                    return "".join(value).strip()
                if key == "esc":
                    return None
                if key == "backspace" and pos:
                    pos -= 1
                    del value[pos]
                elif key == "delete":
                    del value[pos:pos + 1]
                elif key == "clear":
                    value, pos = [], 0
                elif key == "left":
                    pos = max(0, pos - 1)
                elif key == "right":
                    pos = min(len(value), pos + 1)
                elif key == "home":
                    pos = 0
                elif key == "end":
                    pos = len(value)
                elif len(key) == 1 and key.isprintable():
                    value.insert(pos, key)
                    pos += 1
        finally:
            self._cursor(0)


# --------------------------------------------------------------------------
# Application
# --------------------------------------------------------------------------

def label(attrs):
    return attrs.get("title") or attrs.get("name") or "(untitled)"


def natural_key(text):
    """Sort key ignoring case and accents, with 2 before 10."""
    text = "".join(c for c in unicodedata.normalize("NFKD", text.casefold())
                   if not unicodedata.combining(c)).strip()
    parts = re.split("([0-9]+)", text)
    parts[1::2] = [(len(n.lstrip("0")), n.lstrip("0")) for n in parts[1::2]]
    return parts


SORTS = ["library order", "title A-Z", "title Z-A", "newest first",
         "oldest first"]


def sort_books(books, order):
    """Return books in one of the SORTS orders; undated ones come last."""
    if order == "library order":
        return list(books)
    books = sorted(books, key=lambda b: (
        natural_key(label(b)), os.path.basename(b.get("path", ""))),
        reverse=order == "title Z-A")
    if order.startswith("title"):
        return books
    # Sorting is stable, so equal dates stay ordered by title.
    dated = sorted((b for b in books if b.get("date")),
                   key=lambda b: b.get("date"), reverse=order == "newest first")
    return dated + [b for b in books if not b.get("date")]


def edit_lines(old, new):
    """Describe attribute differences, one line each."""
    lines = []
    for key in [*ATTRS, *sorted((old.keys() | new.keys()) - set(ATTRS))]:
        before, after = old.get(key, ""), new.get(key, "")
        if before != after:
            lines.append(f"          {key}: " + (
                "changed" if key == "favicon" else f'"{before}" -> "{after}"'))
    return lines


class App:
    def __init__(self, ui, library, zim_dir):
        self.ui = ui
        self.lib = library
        self.zim_dir = os.path.abspath(zim_dir)
        self.note = ""
        self.checked = {}  # local path -> check_zim() result, for browsing
        self.dropped = {}  # real path -> (local path, id) of earlier entries
        self.rescan()

    def rescan(self):
        self.ui.busy(f"Scanning {self.zim_dir} ...")
        self.files, problems = scan(self.zim_dir)
        status = self.status()
        notes = [f"Skipped: {p}" for p in problems]
        notes += [f"Duplicate of a listed ZIM, ignored: {p}"
                  for p in status.duplicates]
        notes += [f"Cannot check (permissions?): {b.get('path')}"
                  for b in status.unknown]
        if self.lib.maps and (unmapped := [
                p for p in self.files
                if not any(is_below(p, local) for local, _ in self.lib.maps)]):
            notes.append(f"{len(unmapped)} ZIM file(s) are not covered by any "
                         f"--map, e.g. {unmapped[0]}")
        if notes:
            self.ui.message("scan notes", notes)
        self.note = f"Found {len(self.files)} readable ZIM file(s)."

    def status(self):
        return Status(self.lib, self.files)

    def run(self):
        cursor = 0
        while True:
            s = self.status()
            header = [f"Library: {self.lib.path}", f"ZIM dir: {self.zim_dir}"]
            header += [f"Mapped:  {local} is stored as {stored}"
                       for local, stored in self.lib.maps]
            header.append(f"{len(self.lib.books)} entries, unsaved changes: "
                          + ("YES" if self.lib.dirty else "no"))
            items = [
                (f"1  Add new ZIM files ({len(s.new)})", self.add_new),
                (f"2  Remove missing entries ({len(s.missing)})",
                 self.remove_missing),
                (f"3  Fix moved entries ({len(s.moved)})", self.fix_moved),
                ("4  Browse / edit / remove entries", self.browse),
                ("5  Rescan", self.rescan),
                ("6  Save", self.save),
                ("q  Quit", None)]
            key, cursor = self.ui.list(
                "main menu", header, [text for text, _ in items],
                "Up/Down move   Enter or 1-6 select   q quit",
                cursor=cursor, note=self.note)
            self.note = ""
            if key in tuple("123456"):
                cursor = int(key) - 1
            elif key == "esc":
                cursor = len(items) - 1
            elif key != "enter":
                continue
            action = items[cursor][1]
            if action:
                action()
            elif self.quit():
                return

    def add_new(self):
        new = self.status().new
        if not new:
            self.note = "No new ZIM files."
            return
        chosen = self.ui.choose(
            "add new", ["ZIM files that are not in the library:"],
            [os.path.relpath(p, self.zim_dir) for p in new], "add",
            [f"Will be stored as: {self.lib.to_stored(p)}" for p in new])
        added, skipped = 0, []
        for n, i in enumerate(chosen, 1):
            self.ui.busy(f"Reading {n} of {len(chosen)}: {new[i]}")
            try:
                attrs = read_book(new[i])
            except ZimError as e:
                skipped.append(f"Skipped {new[i]}: {e}")
                continue
            if self.lib.by_id(attrs["id"]) is not None:
                skipped.append(f"Skipped {new[i]}: its id is already listed")
                continue
            attrs["path"] = self.lib.to_stored(new[i])
            self.lib.add(attrs)
            added += 1
        if skipped:
            self.ui.message("not added", skipped)
        if chosen:
            self.note = f"Added {added} entries (not saved yet)."

    def in_zim_dir(self, book):
        return is_below(real_path(self.lib.resolve(book.get("path"))),
                        real_path(self.zim_dir))

    def remove_missing(self):
        status = self.status()
        missing = status.missing
        if not missing:
            self.note = "No missing entries."
            return
        header = ["Entries whose ZIM file is gone:"]
        local = [b for b in self.lib.books if b.get("path")]
        suspicious = not self.files or status.gone_count == len(local)
        if suspicious:
            header[:0] = ["*** WARNING: " + (
                "no ZIM files were found in the ZIM dir."
                if not self.files else "every entry's file is missing."),
                "*** Is a drive not mounted, or a path or mapping wrong?"]
        chosen = self.ui.choose(
            "remove missing", header,
            [label(b) + ("" if self.in_zim_dir(b) else "  [outside ZIM dir]")
             + ("  [a different ZIM is at this path]"
                if any(b is r for r in status.replaced) else "")
             for b in missing], "remove",
            [self.describe_path(b) for b in missing])
        if not chosen:
            return
        if suspicious and self.ui.prompt(
                "remove missing", [*header[:2], "", f"Type yes to remove "
                                   f"{len(chosen)} entries anyway:"]) != "yes":
            self.note = "Nothing removed."
            return
        for i in chosen:
            self.lib.remove(missing[i])
        self.note = f"Removed {len(chosen)} entries (not saved yet)."

    def describe_path(self, book):
        stored = book.get("path", "")
        if not stored:
            return "(no path)"
        local = self.lib.resolve(stored)
        return stored if local == stored else f"{stored}  (here: {local})"

    def fix_moved(self):
        moved = self.status().moved
        if not moved:
            self.note = "No moved entries."
            return
        chosen = self.ui.choose(
            "fix moved", ["Entries whose ZIM file was found at another path:"],
            [label(b) for b, _ in moved], "update",
            [f"{b.get('path', '(no path)')} -> {self.lib.to_stored(p)}"
             for b, p in moved])
        for i in chosen:
            book, path = moved[i]
            set_attr(book, "path", self.lib.to_stored(path))
        if chosen:
            self.note = f"Updated {len(chosen)} paths (not saved yet)."

    def find_problems(self):
        """Return {id(entry): description} for entries with problems."""
        books = self.lib.books
        paths = {id(b): self.lib.resolve(b.get("path"))
                 for b in books if b.get("path")}
        path_uses = Counter(paths.values())
        id_uses = Counter(b.get("id") for b in books)
        found = {}
        for book in books:
            path, problems = paths.get(id(book)), []
            if not path:
                problems.append("no path")
            else:
                if path not in self.checked:
                    self.checked[path] = check_zim(path)
                zim_id, problem = self.checked[path]
                if problem:
                    problems.append(problem)
                elif zim_id != book.get("id"):
                    problems.append("file is a different ZIM than this entry "
                                    "describes (ids differ)")
                if path_uses[path] > 1:
                    problems.append("another entry has the same path")
            if id_uses[book.get("id")] > 1:
                problems.append("another entry has the same id")
            if problems:
                found[id(book)] = "; ".join(problems)
        return found

    def browse(self):
        self.ui.busy("Checking the files of all entries ...")
        self.checked.clear()
        needle, order, cursor, marked, note = "", SORTS[0], 0, set(), ""
        only_problems = False

        def matching():
            """The entries to show with the current filter and sorting."""
            problems = self.find_problems()
            return sort_books(
                [b for b in self.lib.books
                 if (id(b) in problems or not only_problems)
                 and needle.lower() in " ".join(
                     b.get(k, "") for k in EDITABLE).lower()], order), problems

        while True:
            books, problems = matching()
            bad = sum(id(b) in problems for b in books)
            key, cursor = self.ui.list(
                "browse", [f"{len(books)} entries" + (
                    f" matching '{needle}'" if needle else "")
                    + f", sorted by: {order}"
                    + (", only problems shown" if only_problems else ""),
                    f"{bad} with problems, marked !" if bad
                    else "No problems found"],
                [f"{'!' if id(b) in problems else ' '} {pad(show(label(b)), 40)}  {pad(show(b.get('date', '')), 10)}"
                 f"  {os.path.basename(b.get('path', ''))}" for b in books],
                "Enter open  Space mark  a all  d remove  / filter  s sort  "
                "p problems  q back",
                [(f"! {problems[id(b)]}: " if id(b) in problems else "")
                 + self.describe_path(b) for b in books], marked, cursor, note)
            note = ""
            if key == "esc":
                return
            if key == "/":
                text = self.ui.prompt("filter", [
                    "Show entries containing (empty = show all):"], needle)
                if text is not None:
                    needle, cursor = text, 0
                    marked.clear()
            elif key in ("s", "p"):
                if key == "s":
                    order = SORTS[(SORTS.index(order) + 1) % len(SORTS)]
                else:
                    only_problems = not only_problems
                # Marks are row numbers, so move them along with their entries.
                kept = {id(books[i]) for i in marked}
                marked = {i for i, b in enumerate(matching()[0])
                          if id(b) in kept}
                cursor = 0
            elif key == "enter" and books:
                opened = books[cursor]
                self.edit(opened)
                if opened.get("path"):  # may have been fixed meanwhile
                    self.checked.pop(self.lib.resolve(opened.get("path")), None)
                marked.clear()
                # A new title or date may have moved it; stay on it.
                cursor = next((i for i, b in enumerate(matching()[0])
                               if b is opened), cursor)
            elif key == "d" and books:
                chosen = [books[i] for i in sorted(marked or {cursor})]
                if self.remove_books(chosen):
                    marked.clear()
                    note = f"Removed {len(chosen)} entries (not saved yet)."

    def remove_books(self, books):
        lines = [f"Remove {len(books)} entries from the library? "
                 "The ZIM files themselves are kept.", ""]
        lines += [f"{label(b)}  {b.get('path', '')}" for b in books]
        if not self.ui.confirm("remove entries", lines, "remove"):
            return False
        for book in books:
            self.lib.remove(book)
        return True

    def edit(self, book):
        cursor, note = 0, ""
        while True:
            header = [f"Entry {book.get('id', '')}",
                      f"Articles: {book.get('articleCount', '0')}   "
                      f"Media: {book.get('mediaCount', '0')}   "
                      f"Size: {book.get('size', '0')} KiB"]
            if problem := self.find_problems().get(id(book)):
                header.append(f"*** Problem: {problem}")
            key, cursor = self.ui.list(
                "edit entry", header,
                [f"{k:12} {book.get(k, '')}" for k in EDITABLE],
                "Enter edit field   r refresh from ZIM   d remove   Esc back",
                [self.describe_path(book) if k == "path" else book.get(k, "")
                 for k in EDITABLE], cursor=cursor, note=note)
            note = ""
            if key == "esc":
                return
            if key == "enter":
                self.edit_field(book, EDITABLE[cursor])
            elif key == "r":
                note = self.refresh(book)
            elif key == "d" and self.remove_books([book]):
                return

    def edit_field(self, book, key):
        old = value = book.get(key, "")
        error = ""
        while True:
            value = self.ui.prompt(f"edit {key}", [f"{label(book)}: {key}"],
                                   value, error)
            if value is None or value == old:
                return
            error = self.check_field(book, key, value)
            if error:
                continue
            if key == "path":
                local = self.lib.resolve(value)
                if file_state(local) != "ok" and not self.ui.confirm(
                        "file not found", [f"{local} was not found.",
                                           "Use this path anyway?"], "use it"):
                    continue
            set_attr(book, key, value)
            return

    def check_field(self, book, key, value):
        """Return what is wrong with a new value, or ''."""
        if not value and key in REQUIRED:
            return f"The {key} cannot be empty."
        if XML_ILLEGAL.search(value):
            return "That contains characters XML cannot store."
        if key == "date" and value:
            try:
                if date.fromisoformat(value).isoformat() != value:
                    raise ValueError
            except ValueError:
                return "Dates must look like 2025-01-31."
        if key == "path" and any(
                b is not book and b.get("path")
                and self.lib.resolve(b.get("path")) == self.lib.resolve(value)
                for b in self.lib.books):
            return "Another entry already uses that path."
        return ""

    def refresh(self, book):
        """Re-read the ZIM file; return a note about the outcome."""
        if not book.get("path"):
            return "This entry has no path."
        try:
            fresh = read_book(self.lib.resolve(book.get("path")))
        except ZimError as e:
            return f"Cannot read the ZIM file: {e}"
        fresh["path"] = book.get("path")
        other = self.lib.by_id(fresh["id"])
        if other is not None and other is not book:
            return "Another entry already has this ZIM file's id."
        new = {k: fresh.get(k, "") for k in ATTRS}
        old = {k: book.get(k, "") for k in ATTRS}
        for key, value in old.items():
            if value == "0" and not new[key]:  # no count and 0 mean the same
                new[key] = value
        if new == old:
            return "Already up to date."
        if not self.ui.confirm("refresh from ZIM", [
                "The ZIM file has these values:", *edit_lines(old, new)],
                "apply"):
            return ""
        for key, value in new.items():
            set_attr(book, key, value)
        return "Refreshed (not saved yet)."

    def summary(self, backup):
        added, removed, edited = self.lib.changes()
        count = len(self.lib.books)
        lines = [f"Pending changes to {self.lib.target} "
                 f"({count - len(added) + len(removed)} -> {count} entries)", ""]
        lines += [f"ADD     {label(a)}  {a.get('path', '')}" for a in added]
        lines += [f"REMOVE  {label(a)}  {a.get('path', '')}" for a in removed]
        for old, new in edited:
            lines.append(f"EDIT    {label(old)}  {old.get('path', '')}")
            lines += edit_lines(old, new)
        return [*lines, "", f"Backup: {backup}" if backup
                else "Backup: none (this is a new file)"]

    def write(self, backup):
        before = self.lib.saved_books
        try:
            try:
                warning = self.lib.save(backup)
            except GroupError:
                if not self.ui.confirm("file access", [
                        f"You are not allowed to keep the group of "
                        f"{self.lib.target}.", "",
                        "If kiwix-serve reads the file through that group, it "
                        "will lose access to it. Nothing was written yet.", "",
                        "Save anyway?"], "save anyway"):
                    self.note = "Not saved. Changes are still pending."
                    return False
                warning = self.lib.save(backup, change_group=True)
        except LibraryError as e:
            self.ui.message("NOT SAVED", [f"Not saved: {e}"])
            return False
        self.dropped |= self.listed_files(before)
        lines = [f"Saved {self.lib.target}"]
        if backup:
            lines.append(f"Original backed up to {backup}")
        if warning:
            lines.append(f"Note: {warning}")
        self.ui.message("saved", lines)
        return True

    def save(self):
        if not self.lib.dirty:
            self.note = "Nothing to save."
            return
        backup = self.lib.backup_path()
        if self.ui.confirm("save", self.summary(backup), "write these changes"):
            self.write(backup)
        else:
            self.note = "Not saved. Changes are still pending."

    def listed_files(self, books):
        """Return {real path: (local path, id)} for entries."""
        paths = [(self.lib.resolve(b["path"]), b.get("id"))
                 for b in books if b.get("path")]
        return {real_path(path): (path, zim_id) for path, zim_id in paths}

    def orphan_report(self):
        """Lines listing ZIM files (full paths) that library.xml lacks.

        Goes by the file as it is on disk, not by discarded changes.
        """
        files, problems = scan(self.zim_dir)  # the folder may have changed
        # A file only counts as listed if the entry describes that very ZIM.
        listed = {(real_path(self.lib.resolve(b["path"])), b.get("id"))
                  for b in self.lib.saved_books if b.get("path")}
        listed_paths = {path for path, _ in listed}
        orphans, dropped = {}, set()
        for path, zim_id in files.items():
            real = real_path(path)
            if (real, zim_id) not in listed:
                orphans[real] = path
                if self.dropped.get(real, ("", None))[1] == zim_id:
                    dropped.add(real)
        for real, (path, _) in self.dropped.items():  # also outside zim_dir
            if (real not in listed_paths and real not in orphans
                    and os.path.isfile(path)):
                orphans[real] = path
                dropped.add(real)
        if not orphans:
            lines = [f"No ZIM files below {self.zim_dir} are missing from "
                     "the library."]
        else:
            lines = [f"{len(orphans)} ZIM file(s) on disk are not in the "
                     "library:", ""]
            lines += [path + ("  [removed from library this session]"
                              if real in dropped else "")
                      for real, path in sorted(orphans.items(),
                                               key=lambda item: item[1])]
        if problems:
            lines += ["", "Could not be checked:", ""]
            lines += problems
        return lines

    def quit(self):
        """Return True when it is fine to exit."""
        if not self.lib.dirty:
            return True
        backup = self.lib.backup_path()
        key = self.ui.text("unsaved changes", self.summary(backup),
                           "s save and quit   d discard and quit   Esc cancel",
                           ("s", "d", "esc"))
        return key == "d" or (key == "s" and self.write(backup))


# --------------------------------------------------------------------------
# Start-up (plain terminal, before the full-screen interface opens)
# --------------------------------------------------------------------------

def open_library(path, maps):
    """Load the library; None if it does not exist and should not be made."""
    path = os.path.expanduser(path)
    if os.path.isdir(path):
        raise LibraryError(f"{path} is a directory, not a library file")
    if not os.path.exists(path):
        if not os.path.isdir(os.path.dirname(os.path.realpath(path))):
            raise LibraryError(f"the folder for {path} does not exist")
        answer = input(f"{show(path)} does not exist. Start a new library? [y/N] ")
        if answer.strip().lower() not in ("y", "yes"):
            return None
    return Library(path, maps)


def open_zim_dir(path):
    path = os.path.expanduser(path)
    if not os.path.isdir(path):
        raise LibraryError(f"{path} is not a directory")
    if not os.access(path, os.R_OK | os.X_OK):
        raise LibraryError(f"{path} is not readable")
    return path


def obtain(arg, prompt, opener):
    """Open the path given as argument, or prompt until one works."""
    if arg is not None:
        result = opener(arg)
        if result is None:
            raise LibraryError("no library file to work on")
        return result
    while True:
        text = input(prompt).strip()
        if not text:
            continue
        try:
            if (result := opener(text)) is not None:
                return result
        except LibraryError as e:
            print(f"  {show(e)}")


def parse_map(text):
    """Parse a LOCAL=STORED argument."""
    local, sep, stored = text.partition("=")
    local = os.path.expanduser(local)
    if not sep or "=" in stored or not (os.path.isabs(local)
                                        and os.path.isabs(stored)):
        raise argparse.ArgumentTypeError(
            f"'{text}' is not LOCAL=STORED with two absolute paths")
    return os.path.normpath(local), os.path.normpath(stored)


def run_app(win, library, zim_dir):
    app = App(Screen(win), library, zim_dir)
    app.run()
    return app


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Full-screen editor for a kiwix library.xml file.",
        epilog="You are asked for LIBRARY_XML or ZIM_DIR if you leave them out.")
    parser.add_argument("library", nargs="?", metavar="LIBRARY_XML")
    parser.add_argument("zim_dir", nargs="?", metavar="ZIM_DIR",
                        help="top folder, searched recursively for .zim files")
    parser.add_argument("--map", action="append", default=[], type=parse_map,
                        metavar="LOCAL=STORED", dest="maps",
                        help="files below LOCAL on this machine are below STORED "
                        "in library.xml, e.g. --map /mnt/nas/zim=/media/zim "
                        "(repeatable)")
    args = parser.parse_args(argv)
    for side in zip(*args.maps):
        if len(set(side)) != len(side):
            parser.error("--map: the same folder is mapped twice")
    if not (sys.stdin.isatty() and sys.stdout.isatty()):
        parser.error("this program needs an interactive terminal")
    try:
        locale.setlocale(locale.LC_ALL, "")
    except locale.Error:
        pass
    library = None

    def discarded():
        return (" Unsaved changes were discarded."
                if library and library.dirty else "")

    try:
        library = obtain(args.library, "Path to library.xml: ",
                         lambda path: open_library(path, args.maps))
        zim_dir = obtain(args.zim_dir, "Folder containing ZIM files: ",
                         open_zim_dir)
        curses.set_escdelay(25)
        app = curses.wrapper(lambda win: run_app(win, library, zim_dir))
        encoding = sys.stdout.encoding or "utf-8"
        for line in app.orphan_report():
            print(show(line).encode(encoding, "replace").decode(encoding))
    except LibraryError as e:
        print(f"error: {show(e)}", file=sys.stderr)
        return 2
    except curses.error as e:
        print(f"error: terminal problem: {e}.{discarded()}", file=sys.stderr)
        return 2
    except (KeyboardInterrupt, EOFError):
        print(f"\nExiting.{discarded()}")
        return 130
    return 0


if __name__ == "__main__":
    sys.exit(main())
