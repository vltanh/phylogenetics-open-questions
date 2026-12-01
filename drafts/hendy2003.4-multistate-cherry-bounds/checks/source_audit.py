#!/usr/bin/env python3
"""Check copied source and exact target signatures without compiling Lean."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
targets = json.loads((root / "docs/targets.json").read_text())
lib = root / "lean/CherryBounds"
pal = root / "lean/palomar/CherryBounds"
challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()
defs = (lib / "Defs.lean").read_text()
def block(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]
assert block(challenge) == block(defs)
assert re.findall(r"^import (.*)$", challenge, re.M) == ["Mathlib"]
def headers(text):
    return {m.group(1): m.group(0).removesuffix(" := by")
            for m in re.finditer(r"^theorem (\w+)\b[\s\S]*? := by", text, re.M)}
for target in targets:
    name = target["name"]
    actual = headers((lib / (target["module"] + ".lean")).read_text())[name]
    assert actual == target["header"] == headers(challenge)[name] == headers(solution)[name], name
    context = "\n".join(target["context"])
    for wrapper in (challenge, solution):
        section = wrapper.split(f"section {target['module']}Targets\n", 1)[1]
        assert section.startswith(context + "\n\n"), name
expected = {t["name"] for t in targets}
assert set(headers(challenge)) == set(headers(solution)) == expected
def strip_comments(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-[\s\S]*?-/", "", text))
for path in list(lib.glob("*.lean")) + [pal / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", strip_comments(path.read_text())), path
assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(targets)
config = json.loads((pal / "comparator.json").read_text())
assert config["theorem_names"] == ["CherryBoundsChallenge." + t["name"] for t in targets]
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
assert config["enable_nanoda"] is True
manifest = json.loads((root / "lean/lake-manifest.json").read_text())
assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
metadata = json.loads((pal / "formalization.yaml").read_text())
assert len(metadata["alignment"]["statements"]) == len(targets)
print(json.dumps({"status": "passed", "matching_targets": len(targets),
                  "complete_implementation_and_solution_sources": True,
                  "Lean_execution": "not invoked by this checker; recorded in docs/verification.md"}, indent=2))
