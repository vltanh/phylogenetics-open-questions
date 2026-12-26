#!/usr/bin/env python3
"""Check source synchronization, schema and package integrity."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib
import zipfile

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc1"


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_comments(source: str) -> str:
    """Remove nested Lean block comments and line comments before the scan."""
    result = []
    depth = 0
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = len(source) if end < 0 else end
        else:
            result.append(source[i])
            i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(result)


def source_audit() -> dict:
    subprocess.run(
        [sys.executable, str(ROOT / "lean/scripts/sync_interfaces.py"), "--check"],
        check=True, stdout=subprocess.PIPE, text=True,
    )
    contract = ROOT / "lean/palomar/RowBarrier"
    config = json.loads((contract / "comparator.json").read_text())
    targets = config["theorem_names"]
    assert targets and len(targets) == len(set(targets))
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert config["enable_nanoda"] is True
    assert config["definition_names"] == [], "Concrete fixed definitions are not definition holes"
    challenge = contract / "Challenge.lean"
    challenge_code = strip_comments(challenge.read_text())
    assert len(re.findall(r"\bsorry\b", challenge_code)) == len(targets)
    imports = re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", challenge_code, re.M)
    assert imports and all(x.startswith("Mathlib.") for x in imports)
    library_files = sorted((ROOT / "lean/RowBarrier").glob("*.lean"))
    proof_files = library_files + [contract / "Solution.lean"]
    for path in proof_files:
        code = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b", code), path
        assert code.startswith("module\n"), path
        assert "public import" in code, path
    metadata = yaml.safe_load((contract / "formalization.yaml").read_text())
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    schema = json.loads(schema_path.read_text())
    jsonschema.Draft7Validator(schema).validate(metadata)
    assert metadata["status"]["sorry_count"] == 0
    assert {x["lean"] for x in metadata["alignment"]["statements"]} == set(targets)
    assert "Comparator" in metadata["review"]["notes"]
    schema_record = json.loads((ROOT / "checks/schema-provenance.json").read_text())
    assert schema_record["sha256"] == digest(schema_path.read_bytes())
    lake = tomllib.loads((ROOT / "lean/lakefile.toml").read_text())
    assert lake["require"][0]["rev"] == MATHLIB
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == mathlib["inputRev"] == MATHLIB
    assert (ROOT / "lean/lean-toolchain").read_text().strip() == TOOLCHAIN
    assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
    paper = (ROOT / "docs/paper.tex").read_text()
    assert "positive rational metric" in paper and "rational costs" in paper
    assert "Partial" in paper and "Comparator" in paper
    finite = json.loads((ROOT / "checks/verification.json").read_text())
    assert finite["status"] == "passed"
    return {
        "status": "passed",
        "matching_targets": len(targets),
        "proof_source_files": len(proof_files),
        "proof_admissions": 0,
        "intentional_challenge_placeholders": len(targets),
        "metadata_schema": "v0.4",
        "schema_sha256": schema_record["sha256"],
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB,
        "verification_kind": "source synchronization, schema and package integrity",
    }


def archive_audit() -> dict:
    from package import inputs
    archive = ROOT / "submission.zip"
    actual_digest = digest(archive.read_bytes())
    assert (ROOT / "submission.zip.sha256").read_text() == actual_digest + "  submission.zip\n"
    sources = inputs()
    expected_manifest = "".join(digest(p.read_bytes()) + "  " + str(p.relative_to(ROOT)) + "\n"
                                for p in sources)
    assert (ROOT / "MANIFEST.sha256").read_text() == expected_manifest
    expected = sources + [ROOT / "MANIFEST.sha256"]
    with zipfile.ZipFile(archive) as z:
        assert sorted(z.namelist()) == sorted(str(p.relative_to(ROOT)) for p in expected)
        assert z.testzip() is None
        for p in expected:
            assert z.read(str(p.relative_to(ROOT))) == p.read_bytes(), p
        for info in z.infolist():
            assert info.date_time == (2000, 1, 1, 0, 0, 0)
    return {"archive": "passed", "archive_files": len(expected), "archive_sha256": actual_digest}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", action="store_true")
    args = parser.parse_args()
    report = source_audit()
    (ROOT / "checks/source-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    if args.archive:
        report.update(archive_audit())
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
