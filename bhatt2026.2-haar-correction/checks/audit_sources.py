#!/usr/bin/env python3
"""Static source audit only. Does not elaborate or kernel-check Lean."""
from pathlib import Path
import importlib.util
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("sync", ROOT / "lean/scripts/sync_submission.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)


def uncomment(text):
    # Nested block comments are handled so prose cannot hide a prohibited declaration.
    out, i, level = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            level += 1
            i += 2
        elif level and text.startswith("-/", i):
            level -= 1
            i += 2
        elif not level and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        else:
            if not level:
                out.append(text[i])
            i += 1
    assert level == 0, "Unclosed Lean block comment"
    return "".join(out)


def main():
    directory = ROOT / "lean/palomar/HaarCorrection"
    for name, expected in zip(("Challenge.lean", "Solution.lean"), sync.expected()):
        assert (directory / name).read_text() == expected, name + " is stale"
    challenge = uncomment((directory / "Challenge.lean").read_text())
    assert re.findall(r"(?m)^import\s+(.+)$", challenge) == ["Mathlib"]
    assert len(re.findall(r"\bsorry\b", challenge)) == len(sync.TARGETS)
    sources = list((ROOT / "lean/HaarCorrection").glob("*.lean")) + [directory / "Solution.lean"]
    for source in sources:
        code = uncomment(source.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), str(source)
    config = json.loads((directory / "comparator.json").read_text())
    assert config["theorem_names"] == ["HaarCorrectionChallenge." + x[0] for x in sync.TARGETS]
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    import yaml
    import jsonschema
    metadata = yaml.safe_load((directory / "formalization.yaml").read_text())
    jsonschema.validate(metadata, json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text()))
    assert len(metadata["alignment"]["statements"]) == len(sync.TARGETS)
    print(json.dumps({"status": "passed", "verification": "static source only; Lean uncompiled",
                      "independent_targets": len(sync.TARGETS), "definitions": "verbatim",
                      "library_solution_source_holes": 0, "added_axiom_declarations": 0,
                      "metadata_schema": "official v0.4"}, indent=2))


if __name__ == "__main__":
    main()
