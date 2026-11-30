#!/usr/bin/env python3
"""Deterministic submission archive, static metadata validation and byte check."""
from pathlib import Path
import argparse
import hashlib
import json
import zipfile

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {"submission.zip", "SUBMISSION.sha256", "MANIFEST.json"}
BUILD_SUFFIXES = {".aux", ".log", ".out", ".toc", ".fls", ".fdb_latexmk", ".pyc"}


def source_files():
    return sorted(p for p in ROOT.rglob("*") if p.is_file()
                  and p.name not in EXCLUDED and p.suffix not in BUILD_SUFFIXES
                  and not any(part in {"__pycache__", ".lake", ".git"} for part in p.relative_to(ROOT).parts))


def validate_metadata():
    import yaml
    import jsonschema
    meta = yaml.safe_load((ROOT / "lean/palomar/CrossBlock/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator(schema).validate(meta)
    targets = json.loads((ROOT / "lean/palomar/CrossBlock/comparator.json").read_text())["theorem_names"]
    mapped = [x["lean"] for x in meta["alignment"]["statements"]]
    if sorted(targets) != sorted(mapped):
        raise ValueError("Metadata does not map exactly the comparator targets")
    return len(targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    count = validate_metadata()
    files = source_files()
    payload = {str(p.relative_to(ROOT)): p.read_bytes() for p in files}
    manifest = {"format": 1, "question": "misof2009.5", "target_count": count,
                "lean_compiled": False,
                "sha256": {name: hashlib.sha256(data).hexdigest() for name, data in payload.items()}}
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    archive = ROOT / "submission.zip"
    expected = {ROOT.name + "/" + k: v for k, v in payload.items()}
    expected[ROOT.name + "/MANIFEST.json"] = manifest_bytes
    if args.check:
        if (ROOT / "MANIFEST.json").read_bytes() != manifest_bytes:
            raise ValueError("Manifest is stale")
        with zipfile.ZipFile(archive) as zf:
            if sorted(zf.namelist()) != sorted(expected):
                raise ValueError("Archive member set mismatch")
            for name, data in expected.items():
                if zf.read(name) != data:
                    raise ValueError("Stale archive member: " + name)
    else:
        (ROOT / "MANIFEST.json").write_bytes(manifest_bytes)
        with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
            for name, data in sorted(expected.items()):
                info = zipfile.ZipInfo(name, date_time=(2026, 11, 29, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                zf.writestr(info, data, compresslevel=9)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    checksum = digest + "  submission.zip\n"
    if args.check:
        if (ROOT / "SUBMISSION.sha256").read_text() != checksum:
            raise ValueError("Archive digest is stale")
    else:
        (ROOT / "SUBMISSION.sha256").write_text(checksum)
    print(json.dumps({"metadata_schema": "official v0.4 snapshot", "targets": count,
                      "payload_files": len(payload), "archive_members": len(expected),
                      "sha256": digest, "byte_check": args.check}, indent=2))


if __name__ == "__main__":
    main()
