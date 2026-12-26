#!/usr/bin/env python3
"""Validate metadata and build a deterministic archive; never invokes Lean."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import zipfile

import jsonschema
import yaml


ROOT = Path(__file__).resolve().parents[1]
OUTPUTS = {"submission.zip", "submission.sha256", "PACKAGE_MANIFEST.json"}
SKIP_SUFFIXES = {".aux", ".log", ".out", ".pyc"}


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    metadata_path = ROOT / "lean/palomar/IndelSpectra/formalization.yaml"
    metadata = yaml.safe_load(metadata_path.read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    targets = metadata["alignment"]["statements"]
    comparator = json.loads((ROOT / "lean/palomar/IndelSpectra/comparator.json").read_text())
    if {target["lean"] for target in targets} != set(comparator["theorem_names"]):
        raise ValueError("Metadata and Comparator targets differ")

    files = {}
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        relative = path.relative_to(ROOT)
        if (relative.as_posix() in OUTPUTS or path.suffix in SKIP_SUFFIXES
                or any(part in {".lake", "__pycache__", ".git"} for part in relative.parts)):
            continue
        files[relative.as_posix()] = path.read_bytes()

    manifest = {
        "question": "fan2020.1",
        "related_question": "xue2026.5",
        "format": "research-draft-with-partial-formal-components",
        "formal_targets": len(targets),
        "paper_fully_formalized": False,
        "lean_compiled": False,
        "comparator_run": False,
        "external_submission": False,
        "metadata_schema": schema["$id"],
        "metadata_schema_valid": True,
        "archive_timestamp": "1980-01-01T00:00:00",
        "files": [{"path": name, "sha256": sha256(data), "bytes": len(data)}
                  for name, data in files.items()],
    }
    manifest_bytes = (json.dumps(manifest, indent=2, ensure_ascii=False) + "\n").encode()
    (ROOT / "PACKAGE_MANIFEST.json").write_bytes(manifest_bytes)
    files["PACKAGE_MANIFEST.json"] = manifest_bytes

    archive = ROOT / "submission.zip"
    with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                         compresslevel=9) as target:
        for name, data in sorted(files.items()):
            info = zipfile.ZipInfo(name, (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            info.create_system = 3
            target.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED,
                            compresslevel=9)
    digest = sha256(archive.read_bytes())
    (ROOT / "submission.sha256").write_text(f"{digest}  submission.zip\n")
    with zipfile.ZipFile(archive) as built:
        if built.testzip() is not None:
            raise ValueError("Archive failed its CRC check")
        for name, data in files.items():
            if built.read(name) != data:
                raise ValueError(f"Archive mismatch: {name}")
    print(json.dumps({"metadata_schema_valid": True, "archive_files": len(files),
                      "archive_sha256": digest, "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
