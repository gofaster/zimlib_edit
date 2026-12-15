import curses
import fcntl
import io
import lzma
import os
import pty
import select
import shutil
import struct
import subprocess
import sys
import tempfile
import termios
import time
import unittest
import uuid
from compression import zstd
from contextlib import redirect_stderr, redirect_stdout
from unittest import mock

import zimlib_edit as ze

EXAMPLE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "example", "library_zim.xml")
UID = "11111111-2222-3333-4444-555555555555"


def make_zim(path, uid=UID, title="Test", kind=5, wide=False, entries=None,
             minor=1, **meta):
    """Write a minimal ZIM. entries: {(ns, path): (mime, data) | (ns, path)}"""
    items = {("M", k): ("text/plain", v.encode())
             for k, v in {"Title": title, **meta}.items() if v is not None}
    items.update(entries or {})
    keys = sorted(items, key=lambda k: (k[0].encode(), k[1].encode()))
    mimes = sorted({v[0] for v in items.values() if isinstance(v[1], bytes)})
    blobs, dirents = [], []
    for ns, p in keys:
        v = items[ns, p]
        if isinstance(v[1], bytes):
            head = struct.pack("<HBcIII", mimes.index(v[0]), 0, ns.encode(), 0,
                               0, len(blobs))
            blobs.append(v[1])
        else:
            head = struct.pack("<HBcII", 0xFFFF, 0, ns.encode(), 0, keys.index(v))
        dirents.append(head + p.encode() + b"\0\0")
    width, fmt = (8, "Q") if wide else (4, "I")
    pos, offsets = (len(blobs) + 1) * width, []
    for b in [*blobs, b""]:
        offsets.append(pos)
        pos += len(b)
    body = struct.pack(f"<{len(offsets)}{fmt}", *offsets) + b"".join(blobs)
    body = {1: bytes, 4: lzma.compress, 5: zstd.compress}[kind](body)
    cluster = bytes([kind | (0x10 if wide else 0)]) + body
    mime_list = b"".join(m.encode() + b"\0" for m in mimes) + b"\0"
    ptr_pos = 80 + len(mime_list)
    at, ptrs = ptr_pos + 8 * len(dirents), []
    for d in dirents:
        ptrs.append(at)
        at += len(d)
    header = struct.pack("<IHH16sIIQQQQIIQ", ze.Zim.MAGIC, 6, minor,
                         uuid.UUID(uid).bytes, len(dirents), 1, ptr_pos,
                         2**64 - 1, at, 80, 2**32 - 1, 2**32 - 1, 0)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "wb") as f:
        f.write(header + mime_list + struct.pack(f"<{len(ptrs)}Q", *ptrs)
                + b"".join(dirents) + struct.pack("<Q", at + 8) + cluster)
    return path


def uid(n):
    return str(uuid.UUID(int=n))


class FakeWindow:
    """Stands in for a curses window; records every screen shown."""

    SPECIAL = {"<enter>": "\n", "<esc>": "\x1b", "<clear>": "\x15",
               "<down>": curses.KEY_DOWN, "<up>": curses.KEY_UP,
               "<left>": curses.KEY_LEFT, "<home>": curses.KEY_HOME,
               "<end>": curses.KEY_END, "<pgdn>": curses.KEY_NPAGE,
               "<bs>": curses.KEY_BACKSPACE, "<resize>": curses.KEY_RESIZE}
    encoding = "utf-8"

    def __init__(self, keys, size):
        self.keys = [k for key in keys for k in
                     ([self.SPECIAL[key]] if key in self.SPECIAL else key)]
        self.size, self.rows, self.screens = size, {}, []

    def getmaxyx(self):
        return self.size

    def keypad(self, _on):
        pass

    def move(self, y, x):
        if not (0 <= y < self.size[0] and 0 <= x < self.size[1]):
            raise curses.error("move")  # like the real one

    def erase(self):
        self.rows = {}

    def addstr(self, y, x, text, _style=0):
        assert 0 <= y < self.size[0] and x == 0
        assert ze.text_width(text) < self.size[1]
        self.rows[y] = text.rstrip()

    def refresh(self):
        self.screens.append("\n".join(self.rows.get(y, "")
                                      for y in range(self.size[0])))

    def get_wch(self):
        if not self.keys:
            raise curses.error("no input")
        return self.keys.pop(0)


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = os.path.realpath(tmp.name)
        self.zims = os.path.join(self.tmp, "zims")
        os.mkdir(self.zims)
        self.xml = os.path.join(self.tmp, "library.xml")

    def zim(self, name, **kw):
        return make_zim(os.path.join(self.zims, name), **kw)

    def write_library(self, *books):
        lib = ze.Library(self.xml)
        for b in books:
            lib.add(b)
        lib.save(None)
        return self.read()

    def read(self, path=None):
        with open(path or self.xml, "rb") as f:
            return f.read()

    def backups(self):
        return [os.path.join(self.tmp, f) for f in sorted(os.listdir(self.tmp))
                if f.endswith(".bak")]

    def run_app(self, *keys, argv=None, answers=(), size=(30, 100)):
        """Run main() against a fake terminal and return all it displayed.

        Strings are typed, names like "<enter>" are keys. Running out of keys
        acts like the terminal going away.
        """
        self.term = FakeWindow(keys, size)
        out = io.StringIO()
        with (mock.patch("builtins.input", side_effect=[*answers, EOFError]),
              mock.patch.object(ze.curses, "wrapper", lambda f: f(self.term)),
              mock.patch.object(ze.curses, "curs_set"),
              mock.patch.object(ze.sys, "stdin", mock.Mock()),
              redirect_stdout(out), redirect_stderr(out)):
            out.isatty = lambda: True
            try:
                self.code = ze.main([self.xml, self.zims] if argv is None
                                    else argv)
            except SystemExit as e:
                self.code = e.code
        self.printed = out.getvalue()
        return "\n".join([*self.term.screens, self.printed])


class ReaderTest(Base):
    def test_compressions_and_offset_widths(self):
        for kind in (1, 4, 5):
            for wide in (False, True):
                with self.subTest(kind=kind, wide=wide):
                    p = self.zim("a.zim", kind=kind, wide=wide, Language="eng",
                                 Counter="text/html=3;image/png=2",
                                 entries={("M", "Illustration_48x48@1"):
                                          ("image/png", b"PNG")})
                    b = ze.read_book(p)
                    self.assertEqual(
                        (b["id"], b["title"], b["language"], b["favicon"],
                         b["faviconMimeType"], b["articleCount"], b["mediaCount"]),
                        (UID, "Test", "eng", "UE5H", "image/png", "3", "2"))
                    self.assertNotIn("creator", b)

    def test_listing_counts_articles(self):
        p = self.zim("a.zim", Counter="text/html=9", entries={
            ("X", "listing/titleOrdered/v1"): ("x/y", b"\0" * 20)})
        self.assertEqual(ze.read_book(p)["articleCount"], "5")

    def test_old_layout_fallbacks(self):
        p = self.zim("my_file.zim", title=None, minor=0, Subtitle="sub", entries={
            ("A", "one"): ("text/html", b"1"), ("A", "two"): ("text/html", b"2"),
            ("I", "pic.png"): ("image/png", b"ICON"),
            ("-", "favicon"): ("I", "pic.png")})
        b = ze.read_book(p)
        self.assertEqual((b["title"], b["description"], b["articleCount"],
                          b["mediaCount"], b["faviconMimeType"]),
                         ("my file", "sub", "2", "1", "image/png"))

    def test_redirect_loop(self):
        p = self.zim("a.zim", entries={("-", "favicon"): ("-", "favicon")})
        with self.assertRaisesRegex(ze.ZimError, "redirect loop"):
            ze.read_book(p)

    def test_corrupt_files_only_raise_zimerror(self):
        p = self.zim("a.zim", Counter="text/html=1")
        good = self.read(p)
        for size in range(len(good)):
            with open(p, "wb") as f:
                f.write(good[:size])
            with self.assertRaises(ze.ZimError):
                ze.read_book(p)
        for i in range(len(good)):
            with open(p, "wb") as f:
                f.write(good[:i] + bytes([good[i] ^ 0xFF]) + good[i + 1:])
            try:
                ze.read_book(p)
            except ze.ZimError:
                pass

    def test_illegal_xml_characters_are_dropped(self):
        self.assertEqual(ze.read_book(self.zim("a.zim", title="a\x1bb"))["title"],
                         "ab")


class ParsingTest(unittest.TestCase):
    def test_tags(self):
        for raw, want in {
            "": "_ftindex:no;_pictures:yes;_videos:yes;_details:yes",
            "preppers": "preppers;_ftindex:no;_pictures:yes;_videos:yes;_details:yes",
            "nopic;novid;nodet;_ftindex":
                "_pictures:no;_videos:no;_details:no;_ftindex:yes",
        }.items():
            self.assertEqual(ze.normalize_tags(raw), want)

    def test_counter_with_mime_parameters(self):
        self.assertEqual(ze.parse_counter(
            'image/svg+xml; charset=utf-8; profile="http://x/1=2;3"=557;'
            "image/webp=10;text/html;raw=true=4"),
            [('image/svg+xml; charset=utf-8; profile="http://x/1=2;3"', 557),
             ("image/webp", 10), ("text/html;raw=true", 4)])

    def test_hostile_counters(self):
        self.assertEqual(ze.parse_counter("text/html=" + "9" * 5000), [])
        start = time.monotonic()
        self.assertEqual(ze.parse_counter("a/b" + ';c="d"' * 10000), [])
        self.assertEqual(ze.parse_counter("a/b;c=d" + ";a/b;c=d" * 8000), [])
        self.assertLess(time.monotonic() - start, 10)
        with self.assertRaises(ze.ZimError):
            ze.parse_counter("x" * (ze.MAX_COUNTER + 1))

    def test_wide_text(self):
        self.assertEqual(ze.pad("\u65e5\u672c\u8a9e", 8), "\u65e5\u672c\u8a9e  ")
        self.assertEqual(ze.clip("\u65e5\u672c\u8a9e", 5), "\u65e5...")
        self.assertEqual("".join(p.strip() for p in ze.wrap("abcdefghij" * 3, 12)),
                         "abcdefghij" * 3)


class LibraryTest(Base):
    def test_example_round_trip(self):
        shutil.copy(EXAMPLE, self.xml)
        lib = ze.Library(self.xml)
        self.assertGreater(len(lib.books), 0)
        # Compared with ==, as a diff of a file this size would take forever.
        self.assertTrue(lib.serialize() == lib.raw)
        # Removing and re-adding any entry is no net change.
        for i in (0, len(lib.books) // 2, -1):
            book = lib.books[i]
            lib.remove(book)
            self.assertTrue(lib.dirty)
            lib.add(dict(book.attrib))
            self.assertFalse(lib.dirty)

    def test_sorted_library_stays_sorted(self):
        books = [dict(b.attrib) for b in ze.Library(EXAMPLE).books[:40]]
        before = self.write_library(*books)
        lib = ze.Library(self.xml)
        ids = [b.get("id") for b in lib.books]
        self.assertEqual(ids, sorted(ids))
        for i in (0, len(ids) // 2, -1):
            book = lib.books[i]
            lib.remove(book)
            lib.add(dict(book.attrib))
            self.assertTrue(lib.serialize() == before)

    def test_empty_root(self):
        for root in (b"<library/>", b"<library></library>"):
            with open(self.xml, "wb") as f:
                f.write(b"<!-- a -->\n" + root + b"\n<!-- z -->\n")
            lib = ze.Library(self.xml)
            lib.add({"id": "a", "path": "a.zim"})
            self.assertEqual(lib.serialize(), b'<!-- a -->\n<library>\n  <book '
                             b'id="a" path="a.zim" />\n</library>\n<!-- z -->\n')

    def test_invalid_files(self):
        for raw in (b"", b"<library>", b"<other/>",
                    b'<?xml version="1.0" encoding="latin-1"?><library/>',
                    b'<?xml version="1.0" encoding="gbk"?><library/>',
                    b'<?xml version="1.0" encoding="bogus"?><library/>',
                    "<library/>".encode("utf-16"),
                    "<library/>".encode("utf-16-le")):
            with open(self.xml, "wb") as f:
                f.write(raw)
            self.run_app()
            self.assertEqual((self.code, self.read()), (2, raw))

    def test_ascii_library_becomes_utf8(self):
        raw = b"<?xml version='1.0' encoding='US-ASCII'?>\n<library/>\n"
        with open(self.xml, "wb") as f:
            f.write(raw)
        lib = ze.Library(self.xml)
        lib.add({"id": "a", "path": "a.zim", "title": "Ma\u00eetre"})
        lib.save(lib.backup_path())
        self.assertIn(b"encoding='UTF-8'", self.read())
        self.assertEqual(ze.Library(self.xml).books[0].get("title"),
                         "Ma\u00eetre")

    def save_with_chown(self, chown, **kw):
        """Save as if the file belonged to another user and group."""
        before = self.write_library({"id": "a", "path": "a.zim"})
        lib = ze.Library(self.xml)
        lib.remove(lib.books[0])
        real = os.stat

        def other_owner(path, *a, **k):
            info = real(path, *a, **k)
            if str(path).endswith(".tmp"):
                info = mock.Mock(st_uid=info.st_uid + 1, st_gid=info.st_gid + 1)
            return info

        with (mock.patch.object(ze.os, "stat", other_owner),
              mock.patch.object(ze.os, "chown", side_effect=chown) as calls):
            try:
                return lib.save(lib.backup_path(), **kw), calls.call_args_list
            except ze.GroupError:
                self.assertEqual((self.read(), self.backups()), (before, []))
                self.assertFalse([f for f in os.listdir(self.tmp)
                                  if f.endswith(".tmp")])
                raise

    def test_group_is_kept_without_permission_for_owner(self):
        warning, calls = self.save_with_chown([PermissionError, None])
        self.assertIn("group was kept", warning)
        self.assertEqual(calls[1].args[1:], (-1, os.stat(self.xml).st_gid))

    def test_losing_the_group_needs_consent(self):
        with self.assertRaises(ze.GroupError):
            self.save_with_chown(PermissionError)

    def test_losing_the_group_with_consent(self):
        warning, _ = self.save_with_chown(PermissionError, change_group=True)
        self.assertIn("owner and group changed", warning)

    def test_save_through_symlink_keeps_mode(self):
        self.write_library({"id": "a", "path": "a.zim"})
        os.chmod(self.xml, 0o640)
        link = os.path.join(self.zims, "link.xml")
        os.symlink(self.xml, link)
        lib = ze.Library(link)
        lib.remove(lib.books[0])
        lib.save(lib.backup_path())
        self.assertTrue(os.path.islink(link))
        self.assertEqual(os.stat(self.xml).st_mode & 0o777, 0o640)


class ScanTest(Base):
    def test_scan_and_status(self):
        new = self.zim("sub/deep/NEW.ZIM", uid=uid(1))
        self.zim("copy.zim", uid=uid(2))           # duplicate of a listed file
        listed = self.zim("listed.zim", uid=uid(2))
        moved = self.zim("new-place.zim", uid=uid(3))
        os.symlink(self.zims, os.path.join(self.zims, "loop"))
        for name in ("bad.zim", "split.zimaa", "notes.txt"):
            with open(os.path.join(self.zims, name), "w") as f:
                f.write("x")
        self.write_library(
            {"id": uid(2), "path": "zims/listed.zim"},   # relative path
            {"id": uid(3), "path": "/nope/old.zim"},
            {"id": uid(4), "path": "/nope/gone.zim"},
            {"id": uid(5), "path": os.path.join(self.zims, "split.zim")},
            {"id": uid(6), "url": "http://example.org/remote.zim"})
        files, problems = ze.scan(self.zims)
        self.assertEqual(set(files) & {new, listed, moved}, {new, listed, moved})
        self.assertEqual(len(problems), 2)
        s = ze.Status(ze.Library(self.xml), files)
        self.assertEqual(s.new, [new])
        self.assertEqual([(b.get("id"), p) for b, p in s.moved], [(uid(3), moved)])
        self.assertEqual([b.get("id") for b in s.missing], [uid(4)])
        self.assertEqual(len(s.duplicates), 1)

    def test_replaced_file(self):
        """The old edition was renamed and a new one took its name."""
        new = self.zim("wiki.zim", uid=uid(2))
        self.write_library({"id": uid(1), "path": new, "title": "Wiki"})
        lib = ze.Library(self.xml)
        s = ze.Status(lib, ze.scan(self.zims)[0])
        self.assertEqual((s.new, s.moved, s.duplicates), ([new], [], []))
        self.assertEqual([b.get("id") for b in s.missing], [uid(1)])

        old = self.zim("wiki_old.zim", uid=uid(1))
        s = ze.Status(lib, ze.scan(self.zims)[0])
        self.assertEqual((s.new, s.missing, s.duplicates), ([new], [], []))
        self.assertEqual([p for _, p in s.moved], [old])

        self.run_app("q")
        self.assertIn("2 ZIM file(s)", self.printed)
        self.assertNotIn("removed from library", self.printed)
        self.run_app("3", "a", "<enter>", "1", "a", "<enter>", "q", "s",
                     "<enter>")
        self.assertEqual({(b.get("id"), b.get("path"))
                          for b in ze.Library(self.xml).books},
                         {(uid(1), old), (uid(2), new)})
        self.assertIn("No ZIM files", self.printed)

    def test_entry_without_path_can_be_linked(self):
        path = self.zim("a.zim", uid=uid(1))
        self.write_library({"id": uid(1), "url": "http://example.org/a.zim"})
        self.run_app("3", "a", "<enter>", "q", "s", "<enter>")
        self.assertEqual(self.code, 0)
        book, = ze.Library(self.xml).books
        self.assertEqual((book.get("path"), book.get("url")),
                         (path, "http://example.org/a.zim"))

    def test_folder_vanishing_during_scan(self):
        self.zim("a.zim")
        self.zim("gone/b.zim")
        real = os.stat

        def flaky(path, *a, **k):
            if str(path).endswith("gone"):
                raise FileNotFoundError(2, "No such file or directory", path)
            return real(path, *a, **k)

        with mock.patch.object(ze.os, "stat", flaky):
            files, problems = ze.scan(self.zims)
        self.assertEqual(len(files), 1)
        self.assertEqual(len(problems), 1)
        self.assertIn("gone", problems[0])

    def test_unencodable_path(self):
        """A lone surrogate fails like any letter does in a legacy locale."""
        self.write_library({"id": uid(1), "path": "/x/a.zim"})
        app = ze.App(mock.Mock(), ze.Library(self.xml), self.zims)
        app.lib.books[0].set("path", "/x/\ud800.zim")
        self.assertEqual(len(app.status().unknown), 1)
        self.assertEqual(list(app.find_problems().values()),
                         ["file cannot be accessed"])
        app.lib._snapshot()
        app.orphan_report()
        self.assertIn("Cannot read", app.refresh(app.lib.books[0]))

    @unittest.skipIf(os.geteuid() == 0, "root ignores permissions")
    def test_unreadable_is_not_missing(self):
        p = self.zim("locked/a.zim")
        os.chmod(os.path.dirname(p), 0)
        try:
            self.assertEqual(ze.file_state(p), "unknown")
        finally:
            os.chmod(os.path.dirname(p), 0o700)


class MenuTest(Base):
    def setUp(self):
        super().setUp()
        self.kept = self.zim("kept.zim", uid=uid(1), title="Kept")
        self.before = self.write_library(
            {"id": uid(1), "path": self.kept, "title": "Kept"},
            {"id": uid(2), "path": "/nope/gone.zim", "title": "Gone"})

    def test_add_remove_edit_save(self):
        self.zim("new.zim", uid=uid(3), title="Fresh")
        out = self.run_app("1", "a", "<enter>", "2", " ", "<enter>",
                           "4", "<enter>", "<enter>", "<clear>", "Renamed",
                           "<enter>", "<esc>", "<esc>", "6", "y", "<enter>", "q")
        self.assertEqual(self.code, 0, out)
        self.assertIn("(2 -> 2 entries)", out)
        self.assertRegex(out, r"ADD +Fresh")
        self.assertRegex(out, r"REMOVE +Gone")
        self.assertIn('title: "Kept" -> "Renamed"', out)
        self.assertLess(out.index("Pending changes"), out.index("Saved "))
        self.assertEqual([b.get("title") for b in ze.Library(self.xml).books],
                         ["Renamed", "Fresh"])
        backup, = self.backups()
        self.assertEqual(self.read(backup), self.before)
        self.assertRegex(backup, r"library\.xml\.\d{4}-\d\d-\d\dT\d{6}\.bak$")

    def test_declining_writes_nothing(self):
        out = self.run_app("2", "a", "<enter>", "6", "<enter>", "n",
                           "q", "<esc>", "q", "d")
        self.assertEqual(self.code, 0)
        self.assertIn("still pending", out)
        self.assertEqual((self.read(), self.backups()), (self.before, []))

    def test_eof_discards(self):
        out = self.run_app("2", "a", "<enter>")
        self.assertIn("Unsaved changes were discarded", out)
        self.assertEqual((self.read(), self.backups()), (self.before, []))

    def test_quit_and_save(self):
        self.run_app("2", "a", "<enter>", "q", "s", "<enter>")
        self.assertEqual((self.code, len(self.backups())), (0, 1))
        self.assertNotIn(b"Gone", self.read())

    def test_nothing_to_save(self):
        self.assertIn("Nothing to save", self.run_app("6", "q"))
        self.assertEqual(self.backups(), [])

    def test_failed_backup_aborts(self):
        lib = ze.Library(self.xml)
        lib.remove(lib.books[0])
        with self.assertRaisesRegex(ze.LibraryError, "backup failed"):
            lib.save(os.path.join(self.tmp, "no", "such", "dir.bak"))
        self.assertEqual(self.read(), self.before)
        self.assertTrue(lib.dirty)

    def test_external_change_aborts(self):
        lib = ze.Library(self.xml)
        lib.remove(lib.books[0])
        with open(self.xml, "ab") as f:
            f.write(b"\n")
        with self.assertRaisesRegex(ze.LibraryError, "changed by something"):
            lib.save(lib.backup_path())
        self.assertEqual((self.read(), self.backups()), (self.before + b"\n", []))

    def test_backups_never_overwritten(self):
        lib = ze.Library(self.xml)
        with mock.patch.object(ze, "datetime") as dt:
            dt.now.return_value = __import__("datetime").datetime(2026, 1, 2)
            for book in lib.books:
                lib.remove(book)
                lib.save(lib.backup_path())
        self.assertEqual(len(self.backups()), 2)

    def test_unmounted_drive_warning(self):
        os.unlink(self.kept)
        out = self.run_app("2", "a", "<enter>", "y", "<enter>", "q")
        self.assertIn("WARNING", out)
        self.assertIn("Nothing removed", out)
        self.assertEqual(self.code, 0)

    def test_fix_moved(self):
        dest = os.path.join(self.zims, "elsewhere.zim")
        os.rename(self.kept, dest)
        self.run_app("3", " ", "<enter>", "q", "s", "<enter>")
        self.assertEqual(ze.Library(self.xml).books[0].get("path"), dest)

    def test_refresh_filter_and_remove(self):
        self.run_app("4", "/", "kept", "<enter>", "<enter>", "r", "y", "<esc>",
                     "/", "<clear>", "gone", "<enter>", "d", "y", "<esc>",
                     "q", "s", "<enter>")
        book, = ze.Library(self.xml).books
        self.assertIn("_ftindex:no", book.get("tags"))

    def test_sorting(self):
        os.unlink(self.xml)
        self.before = self.write_library(*(
            {"id": uid(n), "path": f"/x/{n}.zim", "title": title, **more}
            for n, title, more in (
                (1, "Vol 10", {"date": "2024-05-01"}),
                (2, "\u00c9tude", {"date": "2025-01-01"}),
                (3, "vol 2", {}),
                (4, "Zebra", {"date": "2023-01-01"}),
                (5, "apple", {"date": "2025-01-01"}))))
        books = ze.Library(self.xml).books
        for order, want in (("library order", "12345"), ("title A-Z", "52314"),
                            ("title Z-A", "41325"), ("newest first", "52143"),
                            ("oldest first", "41523")):
            self.assertEqual("".join(b.get("path")[3] for b in
                                     ze.sort_books(books, order)), want, order)

        # Marks stay on their entries in every order; the file is untouched.
        self.run_app("4", " ", *"sssss", "<esc>", "q")
        marked = [[line for line in s.splitlines() if "[x]" in line]
                  for s in self.term.screens if "sorted by" in s][1:]
        self.assertEqual(len(marked), 6)
        for lines in marked:
            self.assertEqual(len(lines), 1)
            self.assertIn("Vol 10", lines[0])
        self.assertEqual((self.code, self.read()), (0, self.before))

    def test_cursor_follows_renamed_entry_when_sorted(self):
        self.run_app("4", "s", "<enter>", "<enter>", "<clear>", "Zed", "<enter>",
                     "<esc>", "d", "y", "<esc>", "q", "s", "<enter>")
        # "Gone" was renamed, moved to the end, and is what d removed.
        self.assertEqual([b.get("title") for b in ze.Library(self.xml).books],
                         ["Kept"])

    def orphans(self):
        """What was printed after the full-screen interface closed."""
        self.assertFalse(any("not in the library:" in s for s in self.term.screens))
        return self.printed

    def test_orphans_listed_after_save_and_quit(self):
        self.zim("sub/never-added.zim", uid=uid(3))
        outside = make_zim(os.path.join(self.tmp, "outside.zim"), uid=uid(4))
        self.write_library_again({"id": uid(4), "path": outside, "title": "Out"})
        # Remove every entry, then save and quit.
        self.run_app("4", "a", "d", "y", "<esc>", "q", "s", "<enter>")
        self.assertEqual(self.code, 0)
        printed = self.orphans()
        self.assertIn("3 ZIM file(s)", printed)
        tag = "  [removed from library this session]"
        self.assertIn(self.kept + tag, printed)
        self.assertIn(outside + tag, printed)
        self.assertIn("never-added.zim\n", printed)
        self.assertNotIn("gone.zim", printed)  # does not exist on disk
        self.assertTrue(os.path.exists(self.kept))

    def write_library_again(self, *books):
        lib = ze.Library(self.xml)
        for b in books:
            lib.add(b)
        lib.save(os.path.join(self.tmp, "setup-backup"))

    def test_orphans_use_the_saved_file_not_discarded_edits(self):
        self.zim("new.zim", uid=uid(3))
        # Save one change; then remove "Kept" but discard that.
        self.run_app("2", "a", "<enter>", "6", "y", "<enter>",
                     "4", "d", "y", "<esc>", "q", "d")
        self.assertEqual(self.code, 0)
        printed = self.orphans()
        self.assertIn("1 ZIM file(s)", printed)
        self.assertIn("new.zim", printed)
        self.assertNotIn("kept.zim", printed)

    def test_orphans_listed_without_changes(self):
        self.run_app("q")
        self.assertEqual(self.code, 0)
        self.assertEqual(self.orphans(), f"No ZIM files below {self.zims} are "
                         "missing from the library.\n")
        new = self.zim("sub/new.zim", uid=uid(3))
        with open(os.path.join(self.zims, "bad.zim"), "w") as f:
            f.write("x")
        # A relative folder argument still gives full paths.
        self.run_app("<enter>", "q", argv=[self.xml, os.path.relpath(self.zims)])
        self.assertEqual(self.code, 0)
        self.assertIn(f"\n{new}\n", self.orphans())
        self.assertIn(os.path.join(self.zims, "bad.zim") + ": ", self.orphans())
        self.assertEqual((self.read(), self.backups()), (self.before, []))

    def test_browse_marks_problems(self):
        with open(os.path.join(self.zims, "bad.zim"), "w") as f:
            f.write("x" * 100)
        split = self.zim("split.zimaa", uid=uid(5))
        self.zim("other.zim", uid=uid(6))
        self.write_library_again(
            {"id": uid(3), "path": "zims/bad.zim", "title": "Corrupt"},
            {"id": uid(4), "path": self.zims, "title": "Folder"},
            {"id": uid(5), "path": split[:-2], "title": "Split"},
            {"id": uid(7), "path": "zims/other.zim", "title": "Other"},
            {"id": uid(8), "path": "zims/x/../other.zim", "title": "Same"},
            {"id": uid(9), "url": "http://example.org/", "title": "Remote"})
        app = ze.App(mock.Mock(), ze.Library(self.xml), self.zims)
        found = app.find_problems()
        got = {b.get("title"): found.get(id(b)) for b in app.lib.books}
        differs = ("file is a different ZIM than this entry describes "
                   "(ids differ); another entry has the same path")
        self.assertEqual(got, {
            "Kept": None, "Split": None, "Gone": "file not found",
            "Corrupt": "cannot read ZIM file: not a ZIM file",
            "Folder": "path is not a file", "Other": differs, "Same": differs,
            "Remote": "no path"})

    def test_problem_mark_disappears_when_fixed(self):
        good = self.zim("found.zim", uid=uid(2))
        self.run_app("4", "<down>", "<enter>", "<end>", "<enter>", "<clear>",
                     good, "<enter>", "<esc>", "<esc>", "q", "d")
        self.assertEqual(self.code, 0)
        browse = [s for s in self.term.screens if "sorted by" in s]
        self.assertRegex(browse[0], r"\] ! Gone")
        self.assertRegex(browse[0], r"\]   Kept")
        self.assertIn("1 with problems", browse[0])
        self.assertIn("! file not found: /nope/gone.zim", browse[1])
        self.assertIn("No problems found", browse[-1])
        self.assertTrue(any("*** Problem: file not found" in s
                            for s in self.term.screens))

    def test_show_only_problems(self):
        good = self.zim("found.zim", uid=uid(2))
        # Mark all, hide "Kept", then fix "Gone" so that nothing is left.
        self.run_app("4", "a", "p", "p", "p", "<enter>", "<end>", "<enter>",
                     "<clear>", good, "<enter>", "<esc>", "p", "q", "q", "d")
        self.assertEqual(self.code, 0)
        shown = [s for s in self.term.screens if "sorted by" in s]
        self.assertIn("only problems shown", shown[2])
        self.assertIn("[x] ! Gone", shown[2])
        self.assertNotIn("Kept", shown[2])
        self.assertIn("[x] ! Gone", shown[3])   # back to all entries:
        self.assertIn("[ ]   Kept", shown[3])   # hidden ones lost their mark
        self.assertIn("(none)", shown[-2])
        self.assertIn("2 entries", shown[-1])

    def test_remove_all_problems_keeps_the_rest(self):
        self.run_app("4", "p", "a", "d", "y", "q", "q", "s", "<enter>")
        self.assertEqual([b.get("title") for b in ze.Library(self.xml).books],
                         ["Kept"])

    def test_group_warning_screen(self):
        real = ze.Library.save

        def save(lib, backup, change_group=False):
            if not change_group:
                raise ze.GroupError("no")
            return real(lib, backup)

        with mock.patch.object(ze.Library, "save", save):
            out = self.run_app("2", "a", "<enter>", "6", "y", "n", "q", "d")
            self.assertIn("will lose access", out)
            self.assertEqual((self.code, self.read()), (0, self.before))
            self.run_app("2", "a", "<enter>", "6", "y", "y", "<enter>", "q")
        self.assertEqual(self.code, 0)
        self.assertNotIn(b"Gone", self.read())

    def test_field_validation(self):
        out = self.run_app(
            "4", "<enter>",
            "<enter>", "<clear>", "<enter>", "<esc>",            # title
            "<end>", "<enter>", "<clear>", "/nope/gone.zim", "<enter>",
            "<clear>", "/nope/x.zim", "<enter>", "n", "<esc>",    # path
            "<up>", "<enter>", "yesterday", "<enter>", "<esc>",   # date
            "<esc>", "<esc>", "q")
        for text in ("Dates must", "cannot be empty", "Another entry",
                     "was not found"):
            self.assertIn(text, out)
        self.assertEqual(self.code, 0)

    def test_line_editor(self):
        self.run_app("4", "<enter>", "<enter>", "<home>", "X", "<end>", "<left>",
                     "<bs>", "\u00e9", "<enter>", "<esc>", "<esc>", "q", "s",
                     "<enter>")
        self.assertEqual(ze.Library(self.xml).books[0].get("title"), "XKe\u00e9t")

    def test_nothing_marked_does_nothing(self):
        out = self.run_app("2", "<enter>", "<esc>", "q")
        self.assertIn("Nothing is marked", out)
        self.assertEqual(self.code, 0)

    def test_any_terminal_size(self):
        for size in ((1, 2), (3, 10), (8, 30), (16, 40), (24, 80), (60, 250)):
            with self.subTest(size=size):
                self.run_app("4", "<pgdn>", "<resize>", "/", "x" * 300, "<esc>",
                             "<enter>", "<esc>", "<esc>", "2", " ", "<enter>",
                             "6", "<down>", "n", "q", "d", size=size)
                self.assertEqual(self.code, 0)

    def test_path_mapping(self):
        with open(self.xml, "rb") as f:
            raw = f.read().replace(self.zims.encode(), b"/media/zim")
        with open(self.xml, "wb") as f:
            f.write(raw)
        self.zim("sub/new.zim", uid=uid(3), title="Fresh")
        out = self.run_app("1", "a", "<enter>", "q", "s", "<enter>", argv=[
            "--map", f"{self.zims}=/media/zim", self.xml, self.zims])
        self.assertIn("Remove missing entries (1)", out)
        self.assertEqual([b.get("path") for b in ze.Library(self.xml).books],
                         ["/media/zim/kept.zim", "/nope/gone.zim",
                          "/media/zim/sub/new.zim"])

    def test_mapping_rules(self):
        lib = ze.Library(self.xml, [("/mnt", "/data"), ("/mnt/zim", "/media/zim"),
                                    (self.tmp, "/data/lib")])
        self.assertEqual(lib.to_stored("/mnt/zim/a.zim"), "/media/zim/a.zim")
        self.assertEqual(lib.to_stored("/mnt/zimX/a.zim"), "/data/zimX/a.zim")
        self.assertEqual(lib.to_stored("/other/a.zim"), "/other/a.zim")
        self.assertEqual(lib.resolve("/media/zim/a.zim"), "/mnt/zim/a.zim")
        # Relative paths start from where kiwix-serve sees the library.
        self.assertEqual(lib.resolve("../../media/zim/a.zim"), "/mnt/zim/a.zim")
        self.assertEqual(lib.resolve("a.zim"), os.path.join(self.tmp, "a.zim"))

    def test_bad_mapping(self):
        for maps in (["nope"], ["a=/b"], ["/a=/b=/c"], ["/a=/b", "/a=/c"]):
            out = self.run_app(argv=[f"--map={m}" for m in maps])
            self.assertEqual(self.code, 2)
            self.assertIn("--map", out)

    def test_prompts_for_missing_paths(self):
        out = self.run_app("q", argv=[], answers=[
            "/nope/nope/x.xml", self.xml, "/nope", self.zims])
        self.assertEqual(self.code, 0)
        self.assertIn("2 entries", out)

    def test_bad_argument(self):
        self.run_app(argv=[self.xml, "/nope"])
        self.assertEqual(self.code, 2)

    def test_create_library(self):
        os.unlink(self.xml)
        self.run_app("1", "a", "<enter>", "6", "y", "<enter>", "q", answers=["y"])
        self.assertEqual((self.code, self.backups()), (0, []))
        self.assertTrue(self.read().startswith(b'<library version="20110515">\n  <book '))


class TerminalTest(Base):
    def test_real_terminal(self):
        """Drive the actual program, with real curses, through a pty."""
        self.zim("new.zim", uid=uid(3), title="Fresh")
        self.write_library({"id": uid(2), "path": "/nope/gone.zim",
                            "title": "Gone"})
        master, slave = pty.openpty()

        def resize(rows, columns):
            fcntl.ioctl(master, termios.TIOCSWINSZ,
                        struct.pack("HHHH", rows, columns, 0, 0))

        resize(24, 80)
        self.addCleanup(os.close, master)
        proc = subprocess.Popen(
            [sys.executable, ze.__file__, self.xml, self.zims], stdin=slave,
            stdout=slave, stderr=slave,
            env={k: v for k, v in os.environ.items()
                 if k not in ("LINES", "COLUMNS")} | {"TERM": "xterm"},
            start_new_session=True,
            preexec_fn=lambda: fcntl.ioctl(0, termios.TIOCSCTTY, 0))
        self.addCleanup(proc.wait)
        self.addCleanup(proc.kill)
        os.close(slave)
        shown = b""

        def wait_for(text):
            nonlocal shown
            deadline = time.monotonic() + 10
            while text not in shown:
                ready = select.select([master], [], [], 0.2)[0]
                if ready:
                    shown += os.read(master, 65536)
                self.assertLess(time.monotonic(), deadline, shown)
            shown = b""

        wait_for(b"Rescan")
        resize(30, 70)
        for text, keys in ((b"Rescan", b"\x1bOB\x1bOA\r"), (b"new.zim", b" \r"),
                           (b"Added 1", b"6"), (b"Backup:", b"y"),
                           (b"backed up", b"\r"), (b"Rescan", b"q")):
            wait_for(text)
            os.write(master, keys)
        self.assertEqual(proc.wait(10), 0)
        self.assertIn(b"Fresh", self.read())
        self.assertEqual(len(self.backups()), 1)


if __name__ == "__main__":
    unittest.main()
