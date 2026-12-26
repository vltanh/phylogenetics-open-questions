#!/usr/bin/env python3
"""Produce/check the deterministic source archive without compiling Lean."""
import argparse
import hashlib
import json
import subprocess
import sys
import zipfile
from pathlib import Path

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "lean" / "palomar" / "BalancedMoments"
EXCLUDED = {"submission.zip", "submission.zip.sha256", "SHA256SUMS"}
SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc", ".gz"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sources():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in EXCLUDED and p.suffix not in SUFFIXES
                  and not any(x in {"__pycache__", ".lake", "tmp", ".git"} for x in p.parts))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_submission.py"), "--check"], check=True)
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    schema = json.loads((PAL / "v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    files = sources()
    manifest = "".join(f"{sha(p.read_bytes())}  {p.relative_to(ROOT).as_posix()}\n" for p in files)
    if args.check:
        assert (ROOT / "SHA256SUMS").read_text() == manifest
    else:
        (ROOT / "SHA256SUMS").write_text(manifest)
        with zipfile.ZipFile(ROOT / "submission.zip", "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for p in files + [ROOT / "SHA256SUMS"]:
                info = zipfile.ZipInfo(p.relative_to(ROOT).as_posix(), date_time=(2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                z.writestr(info, p.read_bytes())
        (ROOT / "submission.zip.sha256").write_text(sha((ROOT / "submission.zip").read_bytes()) + "  submission.zip\n")
    with zipfile.ZipFile(ROOT / "submission.zip") as z:
        assert z.testzip() is None
        expected = {p.relative_to(ROOT).as_posix() for p in files} | {"SHA256SUMS"}
        assert set(z.namelist()) == expected
        for name in expected:
            assert z.read(name) == (ROOT / name).read_bytes(), name
    assert (ROOT / "submission.zip.sha256").read_text() == sha((ROOT / "submission.zip").read_bytes()) + "  submission.zip\n"
    print(f"Official v0.4 metadata validated; {len(files)} source files and archive bytes verified")


if __name__ == "__main__":
    main()
