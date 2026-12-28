"""Validate the package metadata and exact statements."""

import json
import re
import subprocess
import sys
from pathlib import Path

import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
pal = root / "lean" / "palomar" / "LogDetBound"
subprocess.run(
    [sys.executable, "-B", str(root / "checks/generate_palomar.py"), "--check"], check=True
)
y = yaml.safe_load((pal / "formalization.yaml").read_text())
jsonschema.validate(y, json.loads((root / "checks/palomar-v0.4.schema.json").read_text()))
targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
assert targets == [a["lean"] for a in y["alignment"]["statements"]]
assert len(set(targets)) == len(targets)
assert y["status"]["sorry_count"] == y["status"]["sorry_in_definitions"] == 0
assert (pal / "Challenge.lean").read_text().count("  sorry\n") == len(targets)
print("Verified metadata and synchronized interfaces.")


def source_text(p):
    s = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", s)


def local_imports(p):
    return set(re.findall(r"^(?:public )?import LogDetBound\.(\w+)$", source_text(p), re.MULTILINE))


sources = root / "lean" / "LogDetBound"
pending = local_imports(pal / "Challenge.lean")
seen = set()
while pending:
    module = pending.pop()
    assert module.endswith("Defs"), module
    seen.add(module)
    path = sources / (module + ".lean")
    assert not re.search(r"\b(theorem|lemma|axiom|sorry|admit)\b", source_text(path)), path
    pending |= local_imports(path) - seen
assert seen == {p.stem for p in sources.glob("*Defs.lean")}
assert "Challenge" not in local_imports(pal / "Solution.lean")
proofs = set()
for path in [*sources.glob("*.lean"), pal / "Solution.lean", root / "lean" / "LogDetBound.lean"]:
    content = source_text(path)
    assert not re.search(r"\b(sorry|axiom|admit|native_decide)\b", content), path
    if path.parent == sources:
        proofs.update(
            (path.stem, name) for name in re.findall(r"^(?:theorem|lemma) (\w+)", content, re.MULTILINE)
        )
items = json.loads((root / "checks" / "target-map.json").read_text())
assert proofs == {(item["module"], item["source"]) for item in items}
print("Checked theorem-free Challenge imports and proof coverage.")
