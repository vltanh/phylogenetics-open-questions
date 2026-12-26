#!/usr/bin/env python3
"""Source consistency checks; deliberately never invokes Lean."""
from pathlib import Path
import ast
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"


def code_only(text):
    return re.sub(r"/-.*?-/", "", re.sub(r"--[^\n]*", "", text), flags=re.S)


def main():
    subprocess.run([sys.executable, str(LEAN / "scripts/sync_challenge_defs.py"), "--check"], check=True)
    proofs = sorted((LEAN / "ChordalLassos").glob("*.lean"))
    proofs.append(LEAN / "palomar/ChordalLassos/Solution.lean")
    holes = {}
    for path in proofs:
        code = code_only(path.read_text())
        found = re.findall(r"\b(?:sorry|admit|native_decide|implemented_by)\b", code)
        assert not found, (path, found)
        assert not re.search(r"(?m)^\s*(?:axiom|opaque)\s", code), path
        holes[str(path.relative_to(ROOT))] = 0
    challenge = code_only((LEAN / "palomar/ChordalLassos/Challenge.lean").read_text())
    assert len(re.findall(r"\bsorry\b", challenge)) == 10
    assert re.findall(r"(?:public )?import ([^\n]+)", challenge) == ["Mathlib"]
    for path in ROOT.rglob("*.py"):
        if "__pycache__" not in path.parts:
            ast.parse(path.read_text(), filename=str(path))
    import yaml
    import jsonschema
    metadata = yaml.safe_load((LEAN / "palomar/ChordalLassos/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
    jsonschema.Draft202012Validator(schema).validate(metadata)
    result = {
        "target_count": 10,
        "challenge_intentional_holes": 10,
        "library_and_solution_holes": holes,
        "custom_axioms_or_native_evaluators": False,
        "literal_definition_and_statement_match": True,
        "metadata_schema": "v0.4",
        "python_syntax": "passed",
        "lean_compiled": False,
        "kernel_axiom_comparator_nanoda_runs": False,
    }
    (ROOT / "checks/source_audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
