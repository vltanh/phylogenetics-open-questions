#!/usr/bin/env python3
"""Static source/package integrity checks. This does not run Lean."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/RawDeck"


def without_comments(text):
    """Remove nested Lean block comments and line comments; keep newlines."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unclosed block comment"
    return "".join(out)


def shared(text):
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end) + len(end)]


def signature(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    assert match, name
    return match.group(0)


def main():
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    defs = (LEAN / "RawDeck/Defs.lean").read_text()
    assert shared(defs) == shared(challenge), "definition mismatch"
    assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
    assert "import RawDeck.Challenge" not in solution
    for item in targets:
        name = item["name"]
        source = (LEAN / f"RawDeck/{item['module']}.lean").read_text()
        assert signature(source, name) == signature(challenge, name) == signature(solution, name), name
    config = json.loads((PAL / "comparator.json").read_text())
    assert config["theorem_names"] == [f"RawDeckChallenge.{t['name']}" for t in targets]
    files = sorted((LEAN / "RawDeck").glob("*.lean")) + [PAL / "Solution.lean"]
    banned = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b")
    for path in files:
        assert not banned.search(without_comments(path.read_text())), path
    placeholders = len(re.findall(r"\bsorry\b", without_comments(challenge)))
    assert placeholders == len(targets)
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    import yaml
    import jsonschema
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    jsonschema.Draft7Validator(json.loads(schema_path.read_text())).validate(metadata)
    result = {
        "status": "passed",
        "proof_files_scanned": len(files),
        "shared_definitions_identical": True,
        "matching_target_signatures": len(targets),
        "proof_admissions_or_custom_axioms": 0,
        "intentional_challenge_placeholders": placeholders,
        "metadata_schema": "v0.4 passed",
        "lean_compilation": "not run",
        "kernel_and_comparator": "not run",
    }
    (ROOT / "checks/source_audit.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

