"""Validate the package metadata and exact statements."""
from pathlib import Path
import json
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
pal = root / "lean" / "palomar" / "TripletHardness"

y = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(y,json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert targets == [a["lean"] for a in y["alignment"]["statements"]]
assert len(set(targets)) == len(targets)
assert y["status"]["sorry_count"] == y["status"]["sorry_in_definitions"] == 0
assert (pal / "Challenge.lean").read_text().count("  sorry\n") == len(targets)
print("Verified package metadata and Challenge targets.")
