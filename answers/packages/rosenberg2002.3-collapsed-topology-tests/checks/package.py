#!/usr/bin/env python3
"""Build/check a deterministic standalone Palomar preparation archive."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "submission.zip.sha256", "MANIFEST.sha256"}


def members():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in EXCLUDED
                  and not any(part in {".git", ".lake", "__pycache__"} for part in p.relative_to(ROOT).parts)
                  and p.suffix not in {".pyc", ".aux", ".log", ".out", ".olean", ".ilean"})


def sha(data):
    return hashlib.sha256(data).hexdigest()


def expected_manifest(files):
    return "".join(f"{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_targets.py"), "--check"], check=True)
    import yaml
    import jsonschema
    metadata = yaml.safe_load((ROOT / "lean/palomar/CollapsedTopology/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    files = members()
    manifest = expected_manifest(files)
    target = ROOT / "submission.zip"
    if args.check:
        assert (ROOT / "MANIFEST.sha256").read_text() == manifest
        wanted = [ROOT.name + "/" + p.relative_to(ROOT).as_posix() for p in files]
        wanted.append(ROOT.name + "/MANIFEST.sha256")
        with zipfile.ZipFile(target) as archive:
            assert archive.namelist() == sorted(wanted)
            assert archive.testzip() is None
            for p in files:
                assert archive.read(ROOT.name + "/" + p.relative_to(ROOT).as_posix()) == p.read_bytes()
            assert archive.read(ROOT.name + "/MANIFEST.sha256").decode() == manifest
        digest = sha(target.read_bytes())
        assert (ROOT / "submission.zip.sha256").read_text() == digest + "  submission.zip\n"
    else:
        (ROOT / "MANIFEST.sha256").write_text(manifest)
        files = sorted(files + [ROOT / "MANIFEST.sha256"])
        with zipfile.ZipFile(target, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
            for p in files:
                name = ROOT.name + "/" + p.relative_to(ROOT).as_posix()
                info = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                archive.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
        digest = sha(target.read_bytes())
        (ROOT / "submission.zip.sha256").write_text(digest + "  submission.zip\n")
    print(json.dumps({"schema": "v0.4 valid", "archive_entries": len(files) if not args.check else len(files)+1,
                      "archive_sha256": digest, "archive_bytes": target.stat().st_size,
                      "mode": "checked" if args.check else "built"}, indent=2))


if __name__ == "__main__":
    main()
