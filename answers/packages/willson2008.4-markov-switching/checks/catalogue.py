"""Check theorem alignment, proof scope and pinned package revisions."""

import json
import re
from pathlib import Path


root = Path(__file__).resolve().parents[1]
lean = root / "lean"
palomar = lean / "palomar" / "MarkovSwitching"
manifest = json.loads((palomar / "formalization.yaml").read_text())
comparator = json.loads((palomar / "comparator.json").read_text())
expected = comparator["theorem_names"]
assert [item["lean"] for item in manifest["alignment"]["statements"]] == expected
for path in (lean / "MarkovSwitching" / "Main.lean", palomar / "Challenge.lean", palomar / "Solution.lean"):
    text = path.read_text()
    names = re.findall(r"^theorem (\w+)", text, re.MULTILINE)
    assert [name.split(".")[1] for name in expected] == names
    assert bool(re.search(r"^  sorry$", text, re.MULTILINE)) == (path.name == "Challenge.lean")
    assert not re.search(r"^axiom ", text, re.MULTILINE)

lake = json.loads((lean / "lake-manifest.json").read_text())
pins = {package["name"]: package["rev"] for package in lake["packages"]}
assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()
print("Comparator alignment and package pins passed.")
