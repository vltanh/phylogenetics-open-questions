#!/usr/bin/env python3
"""Check copied definitions, theorem headers, and source admissions; do not run Lean."""
import json
from pathlib import Path
import re


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0]


def header(text, name):
    result = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text)
    if result is None:
        raise AssertionError(f"Missing theorem header: {name}")
    return result.group(0)


def without_comments(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"(?m)--.*$", "", text)


def main():
    lean = Path(__file__).resolve().parents[1]
    palomar = lean / "palomar/AnomalyScore"
    targets = json.loads((lean / "scripts/targets.json").read_text())
    challenge = (palomar / "Challenge.lean").read_text()
    solution = (palomar / "Solution.lean").read_text()
    assert shared(challenge) == shared((lean / "AnomalyScore/Defs.lean").read_text())
    for target in targets:
        source = (lean / f"AnomalyScore/{target['module']}.lean").read_text()
        expected = header(source, target["name"])
        assert expected == header(challenge, target["name"])
        assert expected == header(solution, target["name"])
    for path in list((lean / "AnomalyScore").glob("*.lean")) + [palomar / "Solution.lean"]:
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", without_comments(path.read_text())), path
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    comparator = json.loads((palomar / "comparator.json").read_text())
    expected_names = ["AnomalyScoreChallenge." + item["name"] for item in targets]
    assert comparator["theorem_names"] == expected_names
    metadata = json.loads((palomar / "formalization.yaml").read_text())
    assert [item["lean"] for item in metadata["alignment"]["statements"]] == expected_names
    assert all(item["status"] == "reviewed-draft-uncompiled"
               for item in metadata["alignment"]["statements"])
    print(json.dumps({"draft_targets": len(targets), "definition_copy": "exact",
                      "library_solution_admissions": 0, "headers": "exact",
                      "lean_compiled": False, "comparator_run": False}))


if __name__ == "__main__":
    main()
