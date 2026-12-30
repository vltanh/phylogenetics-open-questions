"""Validate the package metadata and exact statements."""
from pathlib import Path
import json
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
pal = root / "lean" / "palomar" / "TripletMin"
import re

def statements(side):
    text = (pal / (side + ".lean")).read_text().split("namespace TripletMinChallenge")[1]
    return [line for line in text.splitlines() if line and not line.startswith(
        ("public import", "  exact ", "  sorry"))]

assert statements("Challenge") == statements("Solution")
mapping = json.loads((root / "checks/target-map.json").read_text())
names = ["TripletMinChallenge." + v["target"] for v in mapping]
proofs = (pal / "Solution.lean").read_text()
assert names == json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert re.findall(r"^  exact (\S+)", proofs, re.M) == [v["namespace"]+"."+v["source"] for v in mapping]
for v in mapping:
    text = (root / "lean" / v["namespace"] / (v["module"] + ".lean")).read_text()
    assert re.search(r"^theorem " + v["source"].split(".")[-1] + r"\b", text, re.M)
challenge = (pal / "Challenge.lean").read_text()
for module, name in [("PartitionIE","Defs"),("TripletMin","Defs"),("TripletMin","Structures")]:
    source = (root / "lean" / module / (name + ".lean")).read_text()
    subject = source.split("attribute [local instance] Classical.propDecidable")[1].split("\nend\nend ")[0].strip()
    assert subject in challenge, name
for file in (root / "lean").rglob("*.lean"):
    if ".lake" in file.parts or file.name == "Challenge.lean":
        continue
    assert not re.search(r"\b(sorry|native_decide|axiom|admit|unsafe)\b", file.read_text()), file
y = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(y,json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert targets == [a["lean"] for a in y["alignment"]["statements"]]
assert len(set(targets)) == len(targets)
assert y["status"]["sorry_count"] == y["status"]["sorry_in_definitions"] == 0
assert (pal / "Challenge.lean").read_text().count("  sorry\n") == len(targets)
print("Verified metadata and synchronized interfaces.")
