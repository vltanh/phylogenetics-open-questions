#!/usr/bin/env python3
"""Static Palomar/source packaging audit; deliberately does not invoke Lean."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re


def code_only(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def headers(text):
    result = {}
    for match in re.finditer(r"(?m)^theorem\s+(\w+)\b", text):
        end = text.index(":= by", match.end())
        result[match.group(1)] = text[match.start():end].strip()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="Optional official v0.4 JSON schema")
    args = parser.parse_args()
    lean = Path(__file__).resolve().parents[1]
    package = lean.parent
    palomar = lean / "palomar" / "SharedClusters"
    challenge = (palomar / "Challenge.lean").read_text()
    solution = (palomar / "Solution.lean").read_text()
    ch, sh = headers(challenge), headers(solution)
    assert ch == sh, "Challenge/Solution statement headers differ"
    comparator = json.loads((palomar / "comparator.json").read_text())
    assert comparator["theorem_names"] == ["SharedClustersChallenge." + name for name in ch]
    assert comparator["challenge_module"] == "SharedClusters.Challenge"
    assert comparator["solution_module"] == "SharedClusters.Solution"
    assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    imports = re.findall(r"(?m)^import\s+(.+)$", challenge)
    assert imports == ["SharedClusters.Defs", "SharedClusters.RunDefs"]
    assert len(re.findall(r"\bsorry\b", code_only(challenge))) == len(ch)
    checked = []
    for path in sorted(lean.rglob("*.lean")):
        if path == palomar / "Challenge.lean" or ".lake" in path.parts:
            continue
        code = code_only(path.read_text())
        assert not re.search(r"\b(sorry|admit|sorryAx)\b", code), path
        assert not re.search(r"(?m)^\s*(axiom|constant)\s", code), path
        assert not re.search(r"(?m)^import\s+SharedClusters\.Challenge\b", code), path
        checked.append(str(path.relative_to(lean)))
    for name in ("Defs", "RunDefs"):
        code = code_only((lean / "SharedClusters" / (name + ".lean")).read_text())
        assert not re.search(r"(?m)^\s*(theorem|lemma|axiom)\s", code), name
    manifest = json.loads((lean / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    assert (package / "docs" / "paper.pdf").read_bytes().startswith(b"%PDF-")
    for name in ("check_minimum.json", "independent_sequences.json"):
        assert json.loads((package / "checks" / name).read_text())["status"] == "passed"
    schema_status = "not requested"
    if args.schema:
        import yaml
        import jsonschema
        metadata = yaml.safe_load((palomar / "formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        assert "axioms" not in metadata["status"]
        schema_status = "v0.4 passed"
    print(json.dumps({"status": "passed", "independent_targets": len(ch),
                      "matching_statement_headers": True,
                      "hole_free_solution_and_library_files": len(checked),
                      "theorem_free_shared_definition_modules": ["Defs", "RunDefs"],
                      "schema": schema_status, "Lean_compilation": "not run",
                      "Comparator_NanoDa": "not run", "executed_axiom_audit": "not run"}, indent=2))


if __name__ == "__main__":
    main()
