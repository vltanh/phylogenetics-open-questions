#!/usr/bin/env python3
"""Build a deterministic Palomar-source archive with an exact content manifest."""
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDE_NAMES = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
EXCLUDE_PARTS = {"__pycache__", ".lake", "preview"}
EXCLUDE_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}


def main():
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and p.name not in EXCLUDE_NAMES
                   and not EXCLUDE_PARTS.intersection(p.relative_to(ROOT).parts)
                   and p.suffix not in EXCLUDE_SUFFIXES)
    manifest = "".join(hashlib.sha256(p.read_bytes()).hexdigest() + "  " +
                       p.relative_to(ROOT).as_posix() + "\n" for p in files)
    manifest_path = ROOT / "MANIFEST.sha256"
    manifest_path.write_text(manifest)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files + [manifest_path]):
            item = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(2026, 11, 29, 0, 0, 0))
            item.compress_type = zipfile.ZIP_DEFLATED
            item.external_attr = 0o100644 << 16
            z.writestr(item, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        for p in files:
            assert z.read(p.relative_to(ROOT).as_posix()) == p.read_bytes()
    print(f"submission.zip: {len(files) + 1} files, SHA256 {digest}")


if __name__ == "__main__":
    main()
