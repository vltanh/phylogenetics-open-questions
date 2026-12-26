#!/usr/bin/env python3
"""Static source/package audit. Never invokes Lean or Lake."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def strip_comments(text):
    result = []
    depth = 0
    i = 0
    while i < len(text):
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text[i:i+2] == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, "unclosed comment"
    return "".join(result)


def main():
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"], check=True)
    modules = sorted((ROOT / "lean/SupertreeRate").glob("*.lean"))
    solution = ROOT / "lean/palomar/SupertreeRate/Solution.lean"
    forbidden = re.compile(r"\b(sorry|admit|axiom|opaque|unsafe|native_decide)\b")
    for path in modules + [solution]:
        assert not forbidden.search(strip_comments(path.read_text())), path
    challenge = ROOT / "lean/palomar/SupertreeRate/Challenge.lean"
    clean = strip_comments(challenge.read_text())
    assert re.findall(r"(?m)^import (.+)$", clean) == ["Mathlib"]
    comparator = json.loads((challenge.parent / "comparator.json").read_text())
    assert len(re.findall(r"\bsorry\b", clean)) == len(comparator["theorem_names"])
    assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert comparator["enable_nanoda"] is True
    canonical = (ROOT / "lean/SupertreeRate/Defs.lean").read_bytes()
    assert challenge.read_bytes().startswith(canonical)
    formalization = ROOT / "lean/palomar/SupertreeRate/formalization.yaml"
    schema_result = "not available"
    try:
        import jsonschema
        import yaml
        metadata = yaml.safe_load(formalization.read_text())
        schema = json.loads((ROOT / "checks/v0.4.schema.json").read_text())
        jsonschema.validate(metadata, schema)
        schema_result = "valid against bundled official v0.4 schema"
    except ImportError:
        pass
    result = {"status": "passed", "proof_modules": len(modules),
              "proof_declarations": sum(len(re.findall(r"(?m)^theorem ", strip_comments(p.read_text()))) for p in modules),
              "palomar_targets": len(comparator["theorem_names"]),
              "canonical_definitions_sha256": hashlib.sha256(canonical).hexdigest(),
              "proof_placeholders": 0, "custom_axiom_declarations": 0,
              "intentional_challenge_holes": len(comparator["theorem_names"]),
              "metadata_schema": schema_result,
              "kernel_elaboration": "not run", "axiom_evaluation": "not run",
              "comparator": "not run", "nanoda": "not run"}
    (ROOT / "checks/static-audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
