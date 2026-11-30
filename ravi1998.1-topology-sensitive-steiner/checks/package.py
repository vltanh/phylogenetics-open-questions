#!/usr/bin/env python3
"""Build/check a deterministic source package without invoking Lean."""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "submission.sha256", "SOURCE_MANIFEST.sha256"}
TEMP_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".pyc"}


def files() -> list[Path]:
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.relative_to(ROOT).as_posix() not in EXCLUDED
                  and p.suffix not in TEMP_SUFFIXES
                  and not any(part in {".lake", "__pycache__", ".git"} for part in p.relative_to(ROOT).parts))


def validate() -> None:
    import jsonschema
    import yaml

    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_interfaces.py"), "--check"], check=True)
    meta = yaml.safe_load((ROOT / "lean/palomar/SteinerTopology/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(meta)
    cfg = json.loads((ROOT / "lean/palomar/SteinerTopology/comparator.json").read_text())
    assert [item["lean"] for item in meta["alignment"]["statements"]] == cfg["theorem_names"]
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    lock = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    assert lock["name"] == "SteinerTopology"
    assert any(p["name"] == "mathlib" and p.get("inputRev") == "v4.37.0-rc1" for p in lock["packages"])
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")


def archive() -> tuple[bytes, str]:
    payload = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in files()]
    manifest = "".join(f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in payload)
    payload.append(("SOURCE_MANIFEST.sha256", manifest.encode()))
    stream = io.BytesIO()
    with zipfile.ZipFile(stream, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name, data in sorted(payload):
            info = zipfile.ZipInfo(name, (2026, 11, 29, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            zf.writestr(info, data)
    return stream.getvalue(), manifest


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    validate()
    data, manifest = archive()
    digest = hashlib.sha256(data).hexdigest()
    checksum = digest + "  submission.zip\n"
    if args.check:
        assert (ROOT / "SOURCE_MANIFEST.sha256").read_text() == manifest, "Source manifest drift"
        assert (ROOT / "submission.zip").read_bytes() == data, "Archive drift"
        assert (ROOT / "submission.sha256").read_text() == checksum, "Checksum drift"
    else:
        (ROOT / "SOURCE_MANIFEST.sha256").write_text(manifest)
        (ROOT / "submission.zip").write_bytes(data)
        (ROOT / "submission.sha256").write_text(checksum)
    with zipfile.ZipFile(io.BytesIO(data)) as zf:
        assert zf.testzip() is None
        count = len(zf.namelist())
    print(f"{'CHECKED' if args.check else 'BUILT'}: {count} archive entries; SHA-256 {digest}")
    print("Metadata v0.4, target alignment, pins and source replay passed. Lean was not run.")


if __name__ == "__main__":
    main()
