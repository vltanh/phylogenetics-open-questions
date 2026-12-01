#!/usr/bin/env python3
"""Static source/package checks. This script never invokes Lean."""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/EuclideanRepulsion"


def statements(text):
    return {m.group(1): re.sub(r"\s+", " ", m.group(0)).strip()
            for m in re.finditer(r"^theorem (\w+)\b[\s\S]*? := by", text, re.M)}


def without_comments(text):
    text = re.sub(r"/\-[\s\S]*?\-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path)
    args = parser.parse_args()
    config = json.loads((PALOMAR / "comparator.json").read_text())
    target_names = config["theorem_names"]
    names = [n.removeprefix("EuclideanRepulsionChallenge.") for n in target_names]
    assert len(names) == len(set(names)) == 22
    assert config["definition_names"] == []
    assert config["enable_nanoda"] is True
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    challenge_text = (PALOMAR / "Challenge.lean").read_text()
    solution_text = (PALOMAR / "Solution.lean").read_text()
    assert re.findall(r"^import (.*)$", challenge_text, re.M) == ["EuclideanRepulsion.Defs"]
    assert re.findall(r"^import (.*)$", solution_text, re.M) == ["EuclideanRepulsion.Robustness"]
    challenge, solution = statements(challenge_text), statements(solution_text)
    library = {}
    proof_paths = sorted((LEAN / "EuclideanRepulsion").glob("*.lean"))
    for path in proof_paths:
        for name, statement in statements(path.read_text()).items():
            assert name not in library, name
            library[name] = statement
    assert set(challenge) == set(solution) == set(names)
    for name in names:
        assert challenge[name] == solution[name] == library[name], name
    defs = (LEAN / "EuclideanRepulsion/Defs.lean").read_text()
    assert not re.search(r"^\s*(theorem|lemma|axiom)\b", without_comments(defs), re.M)
    proof_paths += [PALOMAR / "Solution.lean"]
    for path in proof_paths:
        code = without_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|implemented_by)\b", code), path
    assert len(re.findall(r"\bsorry\b", without_comments(challenge_text))) == len(names)
    audit = (LEAN / "scripts/Audit.lean").read_text()
    assert re.findall(r"^#print axioms (.*)$", audit, re.M) == target_names
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "EuclideanRepulsion"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert mathlib["inputRev"] == "v4.37.0-rc1"
    descriptor = json.loads((ROOT / "SUBMISSION.json").read_text())
    assert descriptor["question_status"] == "Partial"
    assert descriptor["verification_status"] == "source-reviewed-uncompiled"
    assert descriptor["theorem_count"] == len(names)
    assert descriptor["submitted"] is False
    result = {"matched_target_signatures": len(names), "proof_admissions": 0,
              "challenge_placeholders": len(names), "custom_axioms": 0,
              "canonical_definitions": True, "pinned_dependencies": True,
              "lean_invoked": False}
    if args.schema:
        import yaml
        import jsonschema
        data = yaml.safe_load((PALOMAR / "formalization.yaml").read_text())
        schema = json.loads(args.schema.read_text())
        jsonschema.Draft7Validator(schema).validate(data)
        assert data["status"]["verification"] == "source-reviewed-uncompiled"
        assert data["status"]["sorry_count"] == 0
        assert {row["lean"] for row in data["alignment"]["statements"]} == set(target_names)
        result["formalization_schema"] = "v0.4 passed"
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
