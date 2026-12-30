"""Validate the package metadata and exact statements."""

import json
import re
import subprocess
import sys
from pathlib import Path

import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
pal = root / "lean" / "palomar" / "GreedyAnomaly"
subprocess.run(
    [sys.executable, "-B", str(root / "checks/generate_palomar.py"), "--check"],
    check=True,
)
y = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(
    y, json.loads((root / "checks/palomar-v0.4.schema.json").read_text())
)
targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert targets == [a["lean"] for a in y["alignment"]["statements"]]
assert len(set(targets)) == len(targets)
assert y["status"]["sorry_count"] == y["status"]["sorry_in_definitions"] == 0
assert (pal / "Challenge.lean").read_text().count("  sorry\n") == len(targets)

library = root / "lean" / "GreedyAnomaly"


def uncommented(path):
    raw = path.read_text()
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", raw, flags=re.DOTALL))


def imports(path):
    return set(
        re.findall(
            r"^(?:public )?import (?:all )?GreedyAnomaly\.(\w+)$",
            uncommented(path),
            re.MULTILINE,
        )
    )


models = {"Defs", "GraftModel"}
challenge = pal / "Challenge.lean"
sources = re.findall(r"^(?:public )?import (.+)$", uncommented(challenge), re.MULTILINE)
assert sources and all(name.startswith("Mathlib.") for name in sources)
assert not re.search(
    r"\b(?:theorem|lemma|axiom|sorry|admit)\b",
    uncommented(challenge).split("theorem ", 1)[0],
)
assert (
    len(challenge.read_bytes()) <= 100 * 1024
    and len(challenge.read_text().splitlines()) <= 1000
)
needed = {"Defs", "GraftModel"}
visited = set()
while needed:
    name = needed.pop()
    assert name in models, name
    path = library / (name + ".lean")
    assert not re.search(
        r"\b(?:theorem|lemma|axiom|sorry|admit)\b", uncommented(path)
    ), name
    visited.add(name)
    needed.update(imports(path) - visited)
assert visited == models
for path in [
    *library.glob("*.lean"),
    library.with_suffix(".lean"),
    pal / "Solution.lean",
]:
    assert "Challenge" not in imports(path), path
    assert not re.search(r"\b(?:axiom|sorry|admit)\b", uncommented(path)), path
local = {
    (f.stem, n)
    for f in library.glob("*.lean")
    for n in re.findall(
        r"^(?:@\[simp\] )?(?:theorem|lemma) ([\w.]+)", uncommented(f), re.MULTILINE
    )
}
mapping = json.loads((root / "checks/target-map.json").read_text())
assert local >= {(i["module"], i["source"]) for i in mapping}
assert [(a["source"], a["lean"]) for a in y["alignment"]["statements"]] == [
    (i["paper"], "GreedyAnomalyChallenge." + i["target"]) for i in mapping
]
print("Metadata, standalone model, proof coverage and exported interfaces passed.")
