#!/usr/bin/env python3
"""Create or verify a deterministic source submission archive."""
from pathlib import Path
import argparse
import hashlib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
IGNORED = {"submission.zip", "submission.sha256", "MANIFEST.sha256"}
SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".dvi", ".xdv"}


def sources():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in IGNORED and p.suffix not in SUFFIXES
                  and not any(x in {".lake", "__pycache__", "tmp"} for x in p.relative_to(ROOT).parts))


def manifest(paths):
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}\n"
                   for p in paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    paths = sources()
    text = manifest(paths)
    mf = ROOT/"MANIFEST.sha256"
    archive = ROOT/"submission.zip"
    if args.check:
        assert mf.read_text() == text, "source manifest is stale"
    else:
        mf.write_text(text)
        with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for p in paths+[mf]:
                info = zipfile.ZipInfo(f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}", date_time=(2026,11,29,0,0,0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o644 << 16
                z.writestr(info, p.read_bytes())
    with zipfile.ZipFile(archive) as z:
        expected = {f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}":p for p in paths+[mf]}
        assert set(z.namelist()) == set(expected), "archive membership mismatch"
        for name, p in expected.items():
            assert z.read(name) == p.read_bytes(), f"archive differs: {name}"
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()+"  submission.zip\n"
    sha = ROOT/"submission.sha256"
    if args.check:
        assert sha.read_text() == digest
    else:
        sha.write_text(digest)
    print(f"PASS: {len(paths)} source files plus manifest; archive bytes and SHA-256 match.")


if __name__ == "__main__":
    main()
