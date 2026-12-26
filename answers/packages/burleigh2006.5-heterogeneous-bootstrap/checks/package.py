#!/usr/bin/env python3
"""Validate metadata and deterministically assemble/check the submission archive."""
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
GENERATED = {"MANIFEST.sha256", "submission.zip", "submission.zip.sha256"}


def inputs() -> dict[str, bytes]:
    result = {}
    for p in sorted(ROOT.rglob("*")):
        rel = p.relative_to(ROOT)
        if not p.is_file() or any(x in {".git", ".lake", "__pycache__"} for x in rel.parts):
            continue
        if str(rel) in GENERATED or p.suffix in {".pyc", ".aux", ".log", ".out"}:
            continue
        result[rel.as_posix()] = p.read_bytes()
    return result


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def archive(files: dict[str, bytes]) -> bytes:
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for path, data in sorted(files.items()):
            info = zipfile.ZipInfo(ROOT.name + "/" + path, (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            z.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    return out.getvalue()


def validate() -> None:
    try:
        import jsonschema
        import yaml
    except ImportError as exc:
        raise SystemExit("Metadata validation requires PyYAML and jsonschema.") from exc
    meta = yaml.safe_load((ROOT / "lean/palomar/HeterogeneousBootstrap/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.validate(meta, schema)
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_targets.py"), "--check"], check=True)
    target_names = json.loads((ROOT / "lean/palomar/HeterogeneousBootstrap/comparator.json").read_text())["theorem_names"]
    if target_names != [entry["lean"] for entry in meta["alignment"]["statements"]]:
        raise SystemExit("Metadata/comparator target mismatch.")
    if not (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-"):
        raise SystemExit("Missing PDF artifact.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    validate()
    files = inputs()
    manifest = "".join(f"{sha(data)}  {name}\n" for name, data in sorted(files.items())).encode()
    contents = archive({**files, "MANIFEST.sha256": manifest})
    checksum = f"{sha(contents)}  submission.zip\n".encode()
    expected = {"MANIFEST.sha256": manifest, "submission.zip": contents, "submission.zip.sha256": checksum}
    for name, data in expected.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_bytes() != data:
                raise SystemExit(f"Package stale or missing: {name}")
        else:
            path.write_bytes(data)
    print(json.dumps({"source_files": len(files), "archive_entries": len(files) + 1,
                      "metadata_schema": "v0.4", "archive_sha256": sha(contents),
                      "lean_executed": False}, indent=2))


if __name__ == "__main__":
    main()
