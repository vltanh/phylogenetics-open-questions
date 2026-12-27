#!/usr/bin/env python3
"""Build or verify the deterministic, self-contained submission archive."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SKIP_NAMES = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
SKIP_PARTS = {"tmp", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and not any(x in SKIP_PARTS for x in p.relative_to(ROOT).parts)
                  and p.name not in SKIP_NAMES and p.suffix not in SKIP_SUFFIXES)


def main():
    parser = argparse.ArgumentParser(); parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = source_files()
    manifest = "".join(f"{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files)
    target = ROOT / "MANIFEST.sha256"
    if args.check:
        assert target.read_text() == manifest, "source manifest mismatch"
    else:
        target.write_text(manifest)
    entries = files + [target]
    archive = ROOT / "submission.zip"
    if not args.check:
        with zipfile.ZipFile(archive, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for p in sorted(entries):
                info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), (2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o644 << 16
                z.writestr(info, p.read_bytes())
        (ROOT / "submission.sha256").write_text(digest(archive.read_bytes()) + "  submission.zip\n")
    with zipfile.ZipFile(archive) as z:
        assert z.testzip() is None
        assert sorted(z.namelist()) == sorted(p.relative_to(ROOT).as_posix() for p in entries)
        for p in entries:
            assert z.read(p.relative_to(ROOT).as_posix()) == p.read_bytes()
    checksum = digest(archive.read_bytes())
    assert (ROOT / "submission.sha256").read_text() == checksum + "  submission.zip\n"
    print(json.dumps({"status": "passed", "archive_entries": len(entries),
                      "archive_sha256": checksum}, indent=2))


if __name__ == "__main__":
    main()
