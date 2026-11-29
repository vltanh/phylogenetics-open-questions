#!/usr/bin/env python3
"""Static package integrity checks only. Does not invoke Lean or Comparator."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path


def without_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments, retaining newlines."""
    result, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            result.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            result.append("  ")
            i += 2
        elif depth:
            result.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, "Unclosed Lean comment"
    return "".join(result)


def statements(text: str) -> dict[str, str]:
    return {
        match.group(1): " ".join(match.group(0).split())
        for match in re.finditer(r"^theorem (\w+)\b[\s\S]*? := by", text, re.M)
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="Optional v0.4 JSON schema")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    canonical = (root / "LCAWitness/Defs.lean").read_text()
    package = root / "palomar/LCAWitness"
    challenge = (package / "Challenge.lean").read_text()
    solution = (package / "Solution.lean").read_text()
    config = json.loads((package / "comparator.json").read_text())

    assert challenge.startswith(canonical), "Challenge definitions differ from Defs.lean"
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    assert not re.search(r"\b(?:theorem|lemma|axiom)\b", without_comments(canonical))
    targets = [name.removeprefix("LCAWitnessChallenge.") for name in config["theorem_names"]]
    expected = statements(challenge[len(canonical):])
    actual = statements(solution)
    assert list(expected) == targets == list(actual), "Target lists differ"
    assert actual == expected, "Challenge and Solution statements differ"
    canonical_statements = {}
    for path in sorted((root / "LCAWitness").glob("*.lean")):
        source = without_comments(path.read_text())
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", source), path
        canonical_statements.update(statements(source))
    for name, header in expected.items():
        assert canonical_statements[name] == header, f"Source signature mismatch: {name}"
    assert not re.search(r"\b(?:sorry|admit|axiom|native_decide)\b", without_comments(solution))
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    assert not config["definition_names"]
    assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
    if args.schema:
        import jsonschema
        import yaml

        metadata = yaml.safe_load((package / "formalization.yaml").read_text())
        jsonschema.validate(metadata, json.loads(args.schema.read_text()))
        assert [item["lean"] for item in metadata["alignment"]["statements"]] == config["theorem_names"]
    print(json.dumps({"status": "passed", "targets": len(targets),
                      "definitions": "byte-identical independent Challenge copy",
                      "signatures": "Challenge = Solution = source declarations",
                      "schema_validated": bool(args.schema),
                      "Lean_compiled": False, "Comparator_run": False}, indent=2))


if __name__ == "__main__":
    main()
