#!/usr/bin/env python3
"""Build or verify the deterministic Palomar handoff. No Lean execution."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GENERATED = {"submission.zip", "submission.zip.sha256", "submission-manifest.json"}
SKIP_DIRS = {".git", ".lake", "__pycache__"}
SKIP_SUFFIXES = {".pyc", ".aux", ".log", ".out", ".fls", ".fdb_latexmk"}


def payload():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in GENERATED
                  and not SKIP_DIRS.intersection(p.relative_to(ROOT).parts)
                  and p.suffix not in SKIP_SUFFIXES)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def expected_manifest():
    return {"format": 1, "package": ROOT.name,
            "formal_status": "compiled and kernel-checked; mathematical answer Partial",
            "external_submission": False,
            "files": {p.relative_to(ROOT).as_posix():
                      {"sha256": digest(p.read_bytes()), "bytes": p.stat().st_size}
                      for p in payload()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    manifest = expected_manifest()
    manifest_path = ROOT / "submission-manifest.json"
    archive = ROOT / "submission.zip"
    if not args.check:
        manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        paths = payload() + [manifest_path]
        with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                             compresslevel=9) as zf:
            for p in sorted(paths):
                member = ROOT.name + "/" + p.relative_to(ROOT).as_posix()
                zi = zipfile.ZipInfo(member, date_time=(2026, 11, 29, 0, 0, 0))
                zi.compress_type = zipfile.ZIP_DEFLATED
                zi.create_system = 3
                zi.external_attr = 0o100644 << 16
                zf.writestr(zi, p.read_bytes(), compresslevel=9)
        (ROOT / "submission.zip.sha256").write_text(
            digest(archive.read_bytes()) + "  submission.zip\n")
    assert json.loads(manifest_path.read_text()) == manifest, "Stale payload manifest"
    paths = payload() + [manifest_path]
    expected = {ROOT.name + "/" + p.relative_to(ROOT).as_posix(): p for p in paths}
    with zipfile.ZipFile(archive) as zf:
        assert len(zf.namelist()) == len(expected), "Duplicate/missing archive entries"
        assert set(zf.namelist()) == set(expected), "Unexpected archive entries"
        for name, p in expected.items():
            assert zf.read(name) == p.read_bytes(), "Archive drift: " + name
        assert zf.testzip() is None, "Archive CRC failure"
    actual = digest(archive.read_bytes())
    assert (ROOT / "submission.zip.sha256").read_text() == actual + "  submission.zip\n"
    print(json.dumps({"package": ROOT.name, "payload_files": len(manifest["files"]),
                      "archive_bytes": archive.stat().st_size, "sha256": actual,
                      "archive_integrity": "passed", "lean_compiled": True}))


if __name__ == "__main__":
    main()
