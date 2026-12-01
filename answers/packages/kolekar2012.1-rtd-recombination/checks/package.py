#!/usr/bin/env python3
"""Validate source/metadata correspondence and build or check the review archive.

Requires PyYAML and jsonschema (see requirements.txt). This script does not run
Lean, Comparator, NanoDa, or claim to check elaboration. The schema is the
official formalization.yaml v0.4 schema, retained for reproducibility (final blank lines normalized).
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

import jsonschema
import yaml


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "submission.zip"
MANIFEST = ROOT / "MANIFEST.json"
RECEIPT = ROOT / "checks/package-verification.json"
CHECKSUM = ROOT / "submission.zip.sha256"
EXCLUDE = {"submission.zip", "submission.zip.sha256", "MANIFEST.json",
           "checks/package-verification.json"}
SCHEMA_SOURCE = ("https://raw.githubusercontent.com/mathlib-initiative/"
                 "formalization.yaml/main/schema/formalization.schema.json")


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def json_bytes(value) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def source_files() -> list[Path]:
    files = []
    for path in ROOT.rglob("*"):
        if not path.is_file():
            continue
        relative = path.relative_to(ROOT)
        if any(part in {"__pycache__", ".lake", ".git"} for part in relative.parts):
            continue
        if relative.as_posix() in EXCLUDE or path.suffix in {".aux", ".log", ".out", ".pyc"}:
            continue
        files.append(path)
    return sorted(files)


def validate_sources() -> dict:
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge_defs.py"),
                    "--check"], check=True, capture_output=True, text=True)
    proof_files = sorted((ROOT / "lean/RTDMosaic").glob("*.lean"))
    proof_files.append(ROOT / "lean/palomar/RTDMosaic/Solution.lean")
    for path in proof_files:
        text = path.read_text()
        assert not re.search(r"\b(sorry|admit)\b", text), f"proof admission in {path}"
        assert not re.search(r"(?m)^\s*(?:unsafe\s+)?axiom\b", text), f"added axiom in {path}"
    challenge = (ROOT / "lean/palomar/RTDMosaic/Challenge.lean").read_text()
    solution = (ROOT / "lean/palomar/RTDMosaic/Solution.lean").read_text()
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["Mathlib"]
    assert "import RTDMosaic.Challenge" not in solution
    config = json.loads((ROOT / "lean/palomar/RTDMosaic/comparator.json").read_text())
    targets = len(config["theorem_names"])
    assert len(re.findall(r"\bsorry\b", challenge)) == targets
    assert len(set(config["theorem_names"])) == targets
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    schema = json.loads(schema_path.read_text())
    metadata = yaml.safe_load((ROOT / "lean/palomar/RTDMosaic/formalization.yaml").read_text())
    jsonschema.validators.validator_for(schema).check_schema(schema)
    jsonschema.validate(metadata, schema)
    assert metadata["version"] == "v0.4"
    assert {row["lean"] for row in metadata["alignment"]["statements"]} == set(config["theorem_names"])
    assert metadata["status"]["sorry_count"] == 0
    assert all(row["status"] == "draft-uncompiled" for row in metadata["alignment"]["statements"])
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    finite = json.loads((ROOT / "checks/verification.json").read_text())
    assert finite["status"] == "passed"
    return {"public_targets": targets, "intentional_challenge_placeholders": targets,
            "library_and_solution_admissions": 0, "schema": "v0.4",
            "schema_source": SCHEMA_SOURCE, "schema_sha256": digest(schema_path.read_bytes()),
            "schema_validation": "passed", "source_synchronization": "passed",
            "finite_check_receipt": "passed", "lean_compilation": "not run",
            "kernel_axiom_audit": "not run", "comparator": "not run", "nanoda": "not run",
            "palomar_submission": "not performed"}


def build_bytes(files: list[Path], manifest: bytes) -> bytes:
    data = BytesIO()
    with ZipFile(data, "w", compression=ZIP_DEFLATED, compresslevel=9) as archive:
        entries = [(p.relative_to(ROOT).as_posix(), p.read_bytes()) for p in files]
        entries.append(("MANIFEST.json", manifest))
        for name, contents in sorted(entries):
            info = ZipInfo(ROOT.name + "/" + name, date_time=(2026, 11, 29, 0, 0, 0))
            info.compress_type = ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, contents, compress_type=ZIP_DEFLATED, compresslevel=9)
    return data.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify existing archive without rewriting")
    args = parser.parse_args()
    receipt = validate_sources()
    files = source_files()
    manifest = json_bytes({"package": ROOT.name, "result_status": "Partial",
        "proof_status": "mathematically/source-reviewed, uncompiled draft",
        "files": {p.relative_to(ROOT).as_posix(): {"sha256": digest(p.read_bytes()),
                  "bytes": p.stat().st_size} for p in files},
        "excluded_generated_files": sorted(EXCLUDE),
        "note": "The archive contains these sources and this manifest. Its checksum and verification receipt are external to avoid circular hashes."})
    archive = build_bytes(files, manifest)
    checksum = f"{digest(archive)}  submission.zip\n".encode()
    if args.check:
        assert MANIFEST.read_bytes() == manifest, "source manifest is stale"
        assert ARCHIVE.read_bytes() == archive, "archive differs from deterministic rebuild"
        assert CHECKSUM.read_bytes() == checksum, "archive checksum mismatch"
    else:
        MANIFEST.write_bytes(manifest)
        ARCHIVE.write_bytes(archive)
        CHECKSUM.write_bytes(checksum)
    with ZipFile(BytesIO(archive)) as packed:
        assert packed.testzip() is None
        assert len(packed.namelist()) == len(files) + 1
        for path in files:
            assert packed.read(ROOT.name + "/" + path.relative_to(ROOT).as_posix()) == path.read_bytes()
    receipt.update(status="passed", source_files=len(files), archive_entries=len(files) + 1,
                   archive_bytes=len(archive), archive_sha256=digest(archive),
                   source_hashes="passed", deterministic_rebuild="passed", zip_integrity="passed")
    receipt_bytes = json_bytes(receipt)
    if args.check:
        assert RECEIPT.read_bytes() == receipt_bytes, "packaging receipt differs from verification"
    else:
        RECEIPT.write_bytes(receipt_bytes)
    print(receipt_bytes.decode(), end="")


if __name__ == "__main__":
    main()
