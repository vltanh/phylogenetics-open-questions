"""Validate the package metadata and exact statements."""
from pathlib import Path
import json
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
pal = root / "lean" / "palomar" / "RepresentativeLadder"
import re

def statements(side):
    text = (pal / (side + ".lean")).read_text()
    return [line for line in text.splitlines() if line and not line.startswith(
        ("public import", "  exact ", "  sorry"))]

assert statements("Challenge") == statements("Solution")
mapping = json.loads((root / "checks/target-map.json").read_text())
names = ["RepresentativeLadderChallenge." + v["target"] for v in mapping]
proofs = (pal / "Solution.lean").read_text()
assert names == json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert re.findall(r"^  exact RepresentativeLadder\.(\S+)", proofs, re.M) == [v["source"] for v in mapping]
for v in mapping:
    text = (root / "lean/RepresentativeLadder" / (v["module"] + ".lean")).read_text()
    assert re.search(r"^(?:public )?(?:lemma|theorem) " + v["source"].split(".")[-1] + r"\b", text, re.M)
y = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(y,json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert targets == [a["lean"] for a in y["alignment"]["statements"]]
assert len(set(targets)) == len(targets)
assert y["status"]["sorry_count"] == y["status"]["sorry_in_definitions"] == 0
assert (pal / "Challenge.lean").read_text().count("  sorry\n") == len(targets)
print("Verified metadata and synchronized interfaces.")
