#!/usr/bin/env python3
"""Check source hygiene, independent statements, dependencies and metadata.

This deliberately does not call Lean, Lake, Comparator or NanoDa. It cannot
establish parsing, elaboration, kernel correctness or axiom dependency closure.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "lean/scripts"))
from sync_submission import TARGETS, expected_files  # noqa: E402


def remove_comments(source: str) -> str:
    """Remove nested Lean block comments and line comments for lexical checks."""
    out = []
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
            out.append(source[i])
            i += 1
    if depth:
        raise AssertionError("Unterminated Lean block comment")
    return "".join(out)


def main() -> None:
    checked = []
    for relative, expected in expected_files().items():
        actual = ROOT / "lean" / relative
        assert actual.read_text() == expected, f"Out-of-sync generated file: {relative}"
        checked.append(relative)

    sources = sorted((ROOT / "lean").rglob("*.lean"))
    challenge_count = 0
    for path in sources:
        text = remove_comments(path.read_text())
        prohibited = re.findall(r"\b(?:axiom|admit|unsafe|native_decide|implemented_by)\b", text)
        assert not prohibited, (path, prohibited)
        holes = len(re.findall(r"\bsorry\b", text))
        if path.name == "Challenge.lean":
            challenge_count += holes
            imports = re.findall(r"(?m)^(?:public )?import (\S+)", text)
            assert imports == ["Mathlib"], imports
        else:
            assert holes == 0, f"Proof admission in {path}"
        if path.name != "Audit.lean":
            assert text.startswith("module\n"), path
            assert "@[expose] public section" in text, path
    assert challenge_count == len(TARGETS), (challenge_count, len(TARGETS))

    toolchain = (ROOT / "lean/lean-toolchain").read_text().strip()
    assert toolchain == "leanprover/lean4:v4.37.0-rc1", toolchain
    manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8", mathlib["rev"]

    metadata_path = ROOT / "lean/palomar/HDPermutation/formalization.yaml"
    metadata = yaml.safe_load(metadata_path.read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(metadata)
    assert metadata["status"]["research_status"] == "Partial"
    assert metadata["status"]["verification_level"] == "source-reviewed-uncompiled"
    for key in ("kernel_verified", "comparator_executed", "palomar_submitted"):
        assert metadata["status"][key] is False

    correspondence = (ROOT / "THEOREM_MAP.md").read_text()
    for _, name in TARGETS:
        assert f"`{name}`" in correspondence, f"Unmapped formal target: {name}"
    for label in ("Proposition 2.1", "Lemma 2.2", "Lemma 3.1", "Theorem 3.2",
                  "Theorem 4.1", "Corollary 4.2"):
        assert label in correspondence, f"Unmapped paper result: {label}"

    print(json.dumps({
        "status": "passed",
        "lean_source_files": len(sources),
        "exported_targets": len(TARGETS),
        "challenge_placeholders": challenge_count,
        "proof_library_and_solution_admissions": 0,
        "custom_axiom_declarations": 0,
        "independent_challenge_and_matching_interfaces": True,
        "metadata_schema": "formalization.yaml v0.4",
        "mathlib_revision": mathlib["rev"],
        "toolchain": toolchain,
        "lean_compiled": False,
        "kernel_axiom_audit_executed": False,
        "comparator_executed": False,
        "note": "Lexical, synchronization and schema checks only; not a Lean certificate.",
    }, indent=2))


if __name__ == "__main__":
    main()
