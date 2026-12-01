#!/usr/bin/env python3
"""Create or check the deterministic, self-contained source submission archive."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission.zip"
MANIFEST = ROOT / "SOURCE_MANIFEST.sha256"
EXCLUDED = {"submission.zip", "submission.zip.sha256", "SOURCE_MANIFEST.sha256"}
SUFFIXES = {".aux", ".log", ".out", ".pyc"}


def source_files() -> list[Path]:
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in EXCLUDED and p.suffix not in SUFFIXES
                  and "__pycache__" not in p.parts and ".lake" not in p.parts)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = source_files()
    manifest = "".join(f"{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files)
    if args.check:
        assert MANIFEST.read_text() == manifest, "Source manifest differs from current files"
    else:
        MANIFEST.write_text(manifest)
        with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for p in sorted(files + [MANIFEST]):
                info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), (1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                z.writestr(info, p.read_bytes(), compresslevel=9)
        (ROOT / "submission.zip.sha256").write_text(digest(ARCHIVE.read_bytes()) + "  submission.zip\n")
    with zipfile.ZipFile(ARCHIVE) as z:
        assert z.testzip() is None
        expected = {p.relative_to(ROOT).as_posix(): p.read_bytes() for p in files + [MANIFEST]}
        assert set(z.namelist()) == set(expected)
        for name, data in expected.items():
            assert z.read(name) == data, name
    assert (ROOT / "submission.zip.sha256").read_text() == digest(ARCHIVE.read_bytes()) + "  submission.zip\n"
    print(f"Archive and manifest verified: {len(files) + 1} entries; {ARCHIVE.stat().st_size} bytes.")


if __name__ == "__main__":
    main()
