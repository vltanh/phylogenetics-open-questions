"""Check the audited interfaces, manuscript labels and dependency pins."""

import json
from pathlib import Path
import re
import subprocess
import sys


root = Path(__file__).resolve().parents[1]
lean = root / "lean"
palomar = lean / "palomar" / "CharacterAnchors"
subprocess.run([sys.executable, "-B", "scripts/sync_targets.py", "--check"], cwd=lean, check=True)
subprocess.run([sys.executable, "-B", "scripts/update_metadata.py", "--check"], cwd=lean, check=True)
manifest = json.loads((lean / "lake-manifest.json").read_text())
pins = {p["name"]: p["rev"] for p in manifest["packages"]}
assert manifest["name"] == "CharacterAnchors"
assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
assert all(p["url"].startswith("https://github.com/") for p in manifest["packages"])
assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()

theorems = json.loads((lean / "scripts/targets.json").read_text())
paper = (root / "docs/paper.tex").read_text()
labels = re.findall(r"\\begin\{(theorem|lemma|proposition)\}(?:\[.*?\])?\\label\{([^}]+)\}", paper)
mapping = {label: f"{kind.capitalize()} {index}." for index, (kind, label) in enumerate(labels, 1)}
paths = (lean / "scripts/Audit.lean").read_text()
proven = {name: label for label, name in re.findall(
    r'\("([\w:]+)", \x60\x60CharacterAnchors\.(\w+)\)', paths)}
assert set(proven.values()) == set(mapping)
assert set(proven) == {name for _, name, _ in theorems}
for module, name, location in theorems:
    assert location.startswith(mapping[proven[name]])
    assert f"theorem {name} " in (lean / "CharacterAnchors" / f"{module}.lean").read_text()
for path in [lean / "CharacterAnchors.lean", *(lean / "CharacterAnchors").glob("*.lean"),
             palomar / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()), path
print("Paper labels, audited interfaces and dependency pins agree.")
