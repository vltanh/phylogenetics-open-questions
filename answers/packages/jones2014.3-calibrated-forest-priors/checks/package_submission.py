#!/usr/bin/env python3
"""Build a reproducible source/PDF submission archive; no Lean is executed.

The accompanying SHA256SUMS covers each included file and the final ZIP.
It is kept outside the ZIP to avoid a circular archive checksum.
"""
from pathlib import Path
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "palomar-submission.zip"
CHECKSUMS = ROOT / "SHA256SUMS"
SKIP_DIRS = {".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}


def selected(path):
    rel = path.relative_to(ROOT)
    return (path.is_file() and path not in (ARCHIVE, CHECKSUMS)
            and not SKIP_DIRS.intersection(rel.parts)
            and path.suffix not in SKIP_SUFFIXES
            and not path.name.endswith(".synctex.gz"))


def main():
    files = sorted((p for p in ROOT.rglob("*") if selected(p)),
                   key=lambda p: p.relative_to(ROOT).as_posix())
    for path in files:
        if path.is_symlink():
            raise ValueError(f"Refusing a symlink in the package: {path}")
    checksums = []
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as archive:
        for path in files:
            relative = path.relative_to(ROOT).as_posix()
            data = path.read_bytes()
            info = zipfile.ZipInfo(ROOT.name + "/" + relative,
                                   date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, data, compresslevel=9)
            checksums.append(f"{hashlib.sha256(data).hexdigest()}  {relative}")
    with zipfile.ZipFile(ARCHIVE) as archive:
        assert archive.testzip() is None
        assert len(archive.namelist()) == len(files)
    digest = hashlib.sha256(ARCHIVE.read_bytes()).hexdigest()
    checksums.append(f"{digest}  {ARCHIVE.name}")
    CHECKSUMS.write_text("\n".join(checksums) + "\n")
    print(f"Packaged {len(files)} files into {ARCHIVE.name} ({ARCHIVE.stat().st_size} bytes)")
    print(f"SHA256 {digest}")
    print("Lean, Comparator and Palomar submission were not executed.")


if __name__ == "__main__":
    main()
