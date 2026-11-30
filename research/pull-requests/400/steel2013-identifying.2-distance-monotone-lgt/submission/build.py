#!/usr/bin/env python3
"""Build a byte-reproducible source/PDF package from the checked-in files.

The existing paper.pdf is packaged as bytes. Rebuilding the PDF separately may
change TeX timestamps; that is outside this archive reproducibility guarantee.
"""
import hashlib
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SKIP_NAMES = {"palomar-submission.zip", "MANIFEST.sha256", "SHA256SUMS"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}


def source_files():
    return sorted(
        p for p in ROOT.rglob("*") if p.is_file()
        and not any(part in {"__pycache__", ".lake", ".git"} for part in p.relative_to(ROOT).parts)
        and p.name not in SKIP_NAMES and p.suffix not in SKIP_SUFFIXES
    )


def main():
    files = source_files()
    lines = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(ROOT).as_posix()
             for p in files]
    manifest = ROOT / "submission/MANIFEST.sha256"
    manifest.write_text("\n".join(lines) + "\n")
    archive = ROOT / "submission/palomar-submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in sorted(files + [manifest]):
            info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    checksum = hashlib.sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission/SHA256SUMS").write_text(checksum + "  palomar-submission.zip\n")
    print(f"{len(files)} source files; {archive.stat().st_size} archive bytes; sha256 {checksum}")


if __name__ == "__main__":
    main()
