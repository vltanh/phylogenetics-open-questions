#!/usr/bin/env python3
"""Create a deterministic source-and-manuscript archive with SHA-256 checksums."""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.zip"
MANIFEST = ROOT / "SHA256SUMS"
ARCHIVE_HASH = ROOT / "PALOMAR_ARCHIVE.sha256"
SKIP_NAMES = {ARCHIVE.name, MANIFEST.name, ARCHIVE_HASH.name}
SKIP_PARTS = {".lake", "__pycache__", ".git"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    files = [p for p in sorted(ROOT.rglob("*"))
             if p.is_file() and p.name not in SKIP_NAMES
             and not (set(p.relative_to(ROOT).parts) & SKIP_PARTS)
             and p.suffix not in SKIP_SUFFIXES]
    MANIFEST.write_text("".join(f"{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files))
    files.append(MANIFEST)
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for p in sorted(files):
            name = ROOT.name + "/" + p.relative_to(ROOT).as_posix()
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    checksum = digest(ARCHIVE.read_bytes())
    ARCHIVE_HASH.write_text(f"{checksum}  {ARCHIVE.name}\n")
    with zipfile.ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        assert len(archive.namelist()) == len(files)
    print(f"{ARCHIVE.name}: {len(files)} files; SHA-256 {checksum}")


if __name__ == "__main__":
    main()
