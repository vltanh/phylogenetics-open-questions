"""Validate the package metadata and exact statements."""
from pathlib import Path
import json
import subprocess
import sys
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
pal = root / "lean" / "palomar" / "NeighborConditioning"
subprocess.run([sys.executable, "-B", str(root / "checks/generate_palomar.py"), "--check"],check=True)
y = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(y,json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert targets == [a["lean"] for a in y["alignment"]["statements"]]
assert len(set(targets)) == len(targets)
assert y["status"]["sorry_count"] == y["status"]["sorry_in_definitions"] == 0
assert (pal / "Challenge.lean").read_text().count("  sorry\n") == len(targets)
print("Verified metadata and synchronized interfaces.")
