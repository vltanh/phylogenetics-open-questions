"""Check the audited interfaces, manuscript labels and dependency pins."""

import json
from pathlib import Path
import re
import subprocess
import sys

import jsonschema
import yaml


root = Path(__file__).resolve().parents[1]
lean = root / "lean"
palomar = lean / "palomar" / "TemporalRefinement"
subprocess.run([sys.executable, "-B", "scripts/sync_targets.py", "--check"], cwd=lean, check=True)
subprocess.run([sys.executable, "-B", "scripts/update_metadata.py", "--check"], cwd=lean, check=True)
jsonschema.validate(yaml.safe_load((palomar / "formalization.yaml").read_text()),
                    json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
manifest = json.loads((lean / "lake-manifest.json").read_text())
pins = {p["name"]: p["rev"] for p in manifest["packages"]}
assert manifest["name"] == "TemporalRefinement"
assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
assert all(p["url"].startswith("https://github.com/") for p in manifest["packages"])
assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()

theorems = json.loads((lean / "scripts/targets.json").read_text())
paper = (root / "docs/paper.tex").read_text()
labels = re.findall(r"\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
mapping = {label: f"{kind.capitalize()} {index}." for index, (kind, label) in enumerate(labels, 1)}
paths = (lean / "scripts/Audit.lean").read_text()
proven = {name: label for label, name in re.findall(
    r'\("([\w:]+)", \x60\x60TemporalRefinement\.(?:\w+\.)*(\w+)\)', paths)}
assert set(proven.values()) == set(mapping)
assert set(proven) == {name for _, name, _, _ in theorems}
for module, name, location, _ in theorems:
    assert location == proven[name]
    body = (lean / "TemporalRefinement" / f"{module}.lean").read_text()
    assert re.search(r"^theorem (?:\w+\.)?" + re.escape(name) + r"\b", body, re.M), name
for path in [lean / "TemporalRefinement.lean", *(lean / "TemporalRefinement").glob("*.lean"),
             palomar / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()), path
routes = (root / "docs/paper_routes.tsv").read_text().splitlines()
pairs = [row.split("\t")[:3] for row in routes if not row.startswith("#")]
assert pairs == [[label, kind, "1"] for kind, label in labels]

deps = lean / ".lake/route_deps.tsv"
if deps.exists():
    actual = {label: set() for label in mapping}
    edges = [line.split("\t") for line in deps.read_text().splitlines()]
    by_name = {name: label for label, name, _, _ in edges}
    assert len(by_name) == len(theorems)
    for label, proof, key, uses in edges:
        assert label == key == proven[proof.split(".")[-1]]
        actual[label].update(by_name[name] for name in uses.split(",") if name and by_name[name] != label)
    for line in routes:
        if line.startswith("#"):
            continue
        label, _, _, *rest = line.split("\t")
        cited = set(filter(None, ",".join(rest).split(",")))
        assert cited == actual[label], (label, cited, actual[label])
print("Paper labels, audited interfaces and dependency pins agree.")
