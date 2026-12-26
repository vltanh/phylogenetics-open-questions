#!/usr/bin/env python3
"""Build or verify the deterministic, self-contained submission archive."""
import argparse
import hashlib
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ROOT_NAMES = {"README.md", "SUBMISSION.md", "LICENSE", "source-question.json", ".gitignore", "requirements.txt"}
SUFFIXES = {".lean", ".py", ".json", ".yaml", ".toml", ".tex", ".pdf", ".lp", ".txt"}
SKIP_DIRS = {".lake", "__pycache__", ".git"}
LOCAL_CHECKS = {"checks/source_audit.py", "lean/scripts/Audit.lean"}
ARCHIVE = ROOT / "palomar-submission.zip"
MANIFEST = ROOT / "MANIFEST.sha256"
ARCHIVE_HASH = ROOT / "palomar-submission.zip.sha256"


def source_files():
    result = []
    for path in sorted(ROOT.rglob("*")):
        rel = path.relative_to(ROOT)
        if not path.is_file() or rel.as_posix() in LOCAL_CHECKS or any(p in SKIP_DIRS for p in rel.parts):
            continue
        if len(rel.parts) == 1:
            keep = path.name in ROOT_NAMES
        else:
            keep = rel.parts[0] in {"lean", "docs", "checks"} and (
                path.suffix in SUFFIXES or path.name in {"lean-toolchain", ".gitignore"})
        if keep:
            result.append(path)
    return result


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = source_files()
    assert (ROOT / "docs/paper.pdf") in files, "Build the paper first"
    manifest = "".join(f"{digest(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files)
    if args.check:
        assert MANIFEST.read_text() == manifest, "Manifest is stale"
        expected = {f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}": p.read_bytes() for p in files}
        expected[f"{ROOT.name}/{MANIFEST.name}"] = MANIFEST.read_bytes()
        with zipfile.ZipFile(ARCHIVE) as z:
            assert set(z.namelist()) == set(expected), "Archive member mismatch"
            assert z.testzip() is None, "Archive CRC failure"
            for name, data in expected.items():
                assert z.read(name) == data, f"Stale archive member: {name}"
        assert ARCHIVE_HASH.read_text() == f"{digest(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n"
        print(f"PASS: {len(files)} source files, manifest, archive contents and SHA-256")
        return
    MANIFEST.write_text(manifest)
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for p in files + [MANIFEST]:
            info = zipfile.ZipInfo(f"{ROOT.name}/{p.relative_to(ROOT).as_posix()}", (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            z.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    ARCHIVE_HASH.write_text(f"{digest(ARCHIVE.read_bytes())}  {ARCHIVE.name}\n")
    print(f"Built {ARCHIVE.name}: {len(files)} source files plus manifest; {ARCHIVE.stat().st_size} bytes")


if __name__ == "__main__":
    main()
