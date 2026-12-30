#!/usr/bin/env python3
"""Build and byte-check a deterministic Palomar source archive."""
from hashlib import sha256
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED_DIRS = {".git", ".lake", "__pycache__", ".pytest_cache"}
EXCLUDED_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}
EXCLUDED_NAMES = {"submission.zip", "submission.sha256"}


def main():
    assert (ROOT / "docs/paper.pdf").is_file(), "render and inspect the paper first"
    files = sorted(p for p in ROOT.rglob("*") if p.is_file()
                   and not any(part in EXCLUDED_DIRS for part in p.relative_to(ROOT).parts)
                   and p.suffix not in EXCLUDED_SUFFIXES and p.name not in EXCLUDED_NAMES)
    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as out:
        for p in files:
            member = str(Path(ROOT.name) / p.relative_to(ROOT))
            info = zipfile.ZipInfo(member, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            out.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as source:
        assert len(source.namelist()) == len(files)
        for p in files:
            member = str(Path(ROOT.name) / p.relative_to(ROOT))
            assert source.read(member) == p.read_bytes(), member
    digest = sha256(archive.read_bytes()).hexdigest()
    (ROOT / "submission.sha256").write_text(digest + "  submission.zip\n")
    print(f"Packaged and byte-checked {len(files)} files.")
    print("SHA-256:", digest)


if __name__ == "__main__":
    main()
