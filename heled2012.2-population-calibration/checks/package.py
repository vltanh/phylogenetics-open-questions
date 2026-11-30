#!/usr/bin/env python3
"""Create or audit a reproducible Palomar source bundle; never invokes Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission.zip"
MANIFEST = ROOT / "submission-manifest.json"
CHECKSUM = ROOT / "submission.zip.sha256"
IGNORED_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz", ".pyc"}
EXCLUDED = {"submission.zip", "submission.zip.sha256", "submission-manifest.json"}
STAMP = (2026, 11, 29, 0, 0, 0)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in EXCLUDED
                  and p.suffix not in IGNORED_SUFFIXES
                  and not any(x in p.parts for x in (".lake", "__pycache__", ".git")))


def expected_manifest():
    return {
        "format": "sha256-source-manifest-v1",
        "purpose": "Prepared source package; Lean and Palomar execution not performed.",
        "files": {str(p.relative_to(ROOT)): sha(p.read_bytes()) for p in source_files()},
    }


def build():
    MANIFEST.write_text(json.dumps(expected_manifest(), indent=2) + "\n")
    with zipfile.ZipFile(ARCHIVE, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path in sorted(source_files() + [MANIFEST]):
            info = zipfile.ZipInfo(str(path.relative_to(ROOT)), STAMP)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            z.writestr(info, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    CHECKSUM.write_text(sha(ARCHIVE.read_bytes()) + "  submission.zip\n")


def check():
    assert json.loads(MANIFEST.read_text()) == expected_manifest(), "source manifest is stale"
    paths = source_files() + [MANIFEST]
    expected = {str(p.relative_to(ROOT)): p.read_bytes() for p in paths}
    with zipfile.ZipFile(ARCHIVE) as z:
        assert len(z.namelist()) == len(expected), "duplicate or missing archive members"
        assert set(z.namelist()) == set(expected), "archive membership mismatch"
        assert z.testzip() is None, "archive CRC failure"
        for name, data in expected.items():
            assert z.read(name) == data, f"archive content mismatch: {name}"
            assert z.getinfo(name).date_time == STAMP, f"nonfixed timestamp: {name}"
    digest = sha(ARCHIVE.read_bytes())
    assert CHECKSUM.read_text() == digest + "  submission.zip\n", "archive checksum mismatch"
    return {"archive_members": len(expected), "archive_sha256": digest,
            "archive_bytes": ARCHIVE.stat().st_size, "manifest_and_archive_match": True,
            "lean_compiled": False, "kernel_verified": False, "palomar_submitted": False}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing bundle without changing it")
    args = parser.parse_args()
    if not args.check:
        build()
    print(json.dumps(check(), indent=2))
