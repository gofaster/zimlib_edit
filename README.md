# zimlib-edit

Full-screen terminal program that keeps a kiwix `library.xml` in step with a folder of
ZIM files. Needs Python 3.14 or newer and nothing else (no kiwix-tools).

    ./zimlib_edit.py [--map LOCAL=STORED] [LIBRARY_XML] [ZIM_DIR]

You are asked for any path you leave out. `ZIM_DIR` is searched recursively.

- **Add new**: ZIM files that are not in the library.
- **Remove missing**: entries whose ZIM is gone, including when a different ZIM
  (such as a newer edition) now has its file name. ZIM files are never touched.
- **Fix moved**: entries whose ZIM turned up at another path, or that had no path.
- **Browse**: filter, edit, refresh from the ZIM file, or remove entries. Press
  `s` to cycle the sorting: library order, title A-Z, title Z-A, newest first,
  oldest first. This only affects the display, not the file. Entries with a
  problem are marked `!`, and the reason is shown when you select them: file not
  found or unreadable, not a ZIM file, a different ZIM than the entry describes,
  no path, or a path or id shared with another entry. Press `p` to show only
  those entries, and again to show all.

Keys are listed at the bottom of every screen: arrows move, Space marks, `a`
marks all, Enter accepts, Esc goes back.

Changes stay in memory until you save. Saving shows a summary, asks for
confirmation, and first copies the original to
`library.xml.<YYYY-MM-DDTHHMMSS>.bak` next to it. Backups are never deleted.

When you quit, the full paths of all ZIM files on disk that are not in the
library file are printed to the terminal, whether or not you changed anything.
Those you removed from the library in this session are marked.

## Path mapping

New entries store absolute paths. If kiwix-serve sees the files elsewhere than
this machine does (Docker, network mounts), say so with `--map`:

    ./zimlib_edit.py --map /mnt/nas/zim=/media/zim library.xml /mnt/nas/zim

Files below `/mnt/nas/zim` are then stored as `/media/zim/...`, and existing
`/media/zim/...` entries are looked up below `/mnt/nas/zim`. Repeat the option
for more folders; the longest match wins. Relative entries start from the
library's own folder, so map that folder too if it also differs.

Split ZIM files (`.zimaa`, ...) are not added.

Tests: `python3 -m unittest`
