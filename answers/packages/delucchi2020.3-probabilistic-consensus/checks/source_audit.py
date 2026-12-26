#!/usr/bin/env python3
"""Check source synchronization, theorem targets, metadata, and admissions.

This is a textual source audit. It does not elaborate Lean, collect kernel
axioms, execute Comparator, or establish theorem correctness.
Requires PyYAML and jsonschema, solely to validate the submission metadata.
"""
from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
sys.path.insert(0, str(LEAN / "scripts"))
from sync_palomar import CHALLENGE_NS, NS, TARGETS, declaration_header, outputs


def without_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments, preserving newlines."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            out.extend("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.extend("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                break
            out.append("\n")
            i = end + 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean block comment"
    return "".join(out)


def main() -> None:
    generated = outputs()
    for path, expected in generated.items():
        assert path.read_text() == expected, f"Regenerate {path.relative_to(ROOT)}"
    base = LEAN / "palomar" / NS
    challenge = (base / "Challenge.lean").read_text()
    solution = (base / "Solution.lean").read_text()
    for label, text in (("Challenge", challenge), ("Solution", solution)):
        imports = re.findall(r"^import\s+(.+)$", text, re.M)
        assert imports == ["Mathlib"], (label, imports)
    for _, name, _ in TARGETS:
        assert declaration_header(challenge, name) == declaration_header(solution, name), name
    banned = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
    supplement = LEAN / "palomar" / "OccurrencePriority"
    extra_targets = json.loads((supplement / "comparator.json").read_text())["theorem_names"]
    extra_solution = (supplement / "Solution.lean").read_text()
    extra_challenge = (supplement / "Challenge.lean").read_text()
    assert re.findall(r"^import\s+(.+)$", extra_solution, re.M) == ["Mathlib"]
    for name in extra_targets:
        assert declaration_header(extra_challenge, name) == declaration_header(extra_solution, name)
    expected_holes = {
        base / "Challenge.lean": len(TARGETS),
        supplement / "Challenge.lean": len(extra_targets),
    }
    source_hashes = {}
    for path in sorted(LEAN.rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        text = path.read_text()
        tokens = banned.findall(without_comments(text))
        if path in expected_holes:
            assert tokens == ["sorry"] * expected_holes[path], tokens
        else:
            assert not tokens, (str(path), tokens)
        source_hashes[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    comparator = json.loads((base / "comparator.json").read_text())
    expected_names = [f"{CHALLENGE_NS}.{name}" for _, name, _ in TARGETS]
    assert comparator["theorem_names"] == expected_names
    assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    metadata = yaml.safe_load((base / "formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks" / "formalization-v0.4.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    assert metadata["version"] == "v0.4"
    assert metadata["status"]["sorry_count"] == 0
    assert [x["lean"] for x in metadata["alignment"]["statements"]] == expected_names
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    packages = {p["name"]: p for p in manifest["packages"]}
    assert packages["mathlib"]["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert all(re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in packages.values())
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    report = {
        "status": "source-audit-passed",
        "challenge_targets": sum(expected_holes.values()),
        "intentional_challenge_holes": sum(expected_holes.values()),
        "proof_source_admissions": 0,
        "nonstandard_axiom_declarations": 0,
        "standalone_imports": ["Mathlib"],
        "generated_solution_matches_library": True,
        "challenge_solution_headers_match": True,
        "formalization_schema": "v0.4",
        "metadata_schema_valid": True,
        "dependencies_pinned": True,
        "scope": "source correspondence and metadata",
        "palomar_submitted": False,
        "source_sha256": source_hashes,
    }
    (ROOT / "checks" / "source_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
