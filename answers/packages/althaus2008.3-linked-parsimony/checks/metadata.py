from pathlib import Path
import json
import yaml
import jsonschema

root = Path(__file__).resolve().parents[1]
pal = root / "lean/palomar/LinkedParsimony"
doc = yaml.safe_load((pal / "formalization.yaml").read_text())
schema = json.loads((root / "checks/formalization-v0.4.schema.json").read_text())
cfg = json.loads((pal / "comparator.json").read_text())
jsonschema.validate(doc, schema)
rows = json.loads((root / "lean/scripts/targets.json").read_text())
mapped = [(item["lean"], item["source"]) for item in doc["alignment"]["statements"]]
assert mapped == [("LinkedParsimonyChallenge."+name, label) for _, name, label in rows]
assert [name for name, _ in mapped] == cfg["theorem_names"]
assert [r["declaration"] for r in doc["status"]["targets"]] == cfg["theorem_names"]
assert doc["status"]["axioms"] == cfg["permitted_axioms"]
assert doc["status"]["sorry_count"] == doc["status"]["sorry_in_definitions"] == 0
print("Metadata, comparison targets and proof mapping agree.")
