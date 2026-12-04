"""Check alignment of the local Lean and Palomar draft targets without compiling."""

import json
import re
from pathlib import Path


root = Path(__file__).resolve().parents[1]
lean = root / "lean"
palomar = lean / "palomar" / "RefinementPosterior"
formalization = (palomar / "formalization.yaml").read_text()
comparator = json.loads((palomar / "comparator.json").read_text())
expected = comparator["theorem_names"]
assert re.findall(r"^    lean: (\S+)$", formalization, re.MULTILINE) == expected
for filename, namespace in [
    (lean / "RefinementPosterior" / "Main.lean", "RefinementPosterior"),
    (palomar / "Challenge.lean", "RefinementPosteriorChallenge"),
    (palomar / "Solution.lean", "RefinementPosteriorChallenge"),
]:
    text = filename.read_text()
    names = re.findall(r"^theorem (\w+)", text, re.MULTILINE)
    assert [name.split(".")[1] for name in expected] == names
    assert re.search(rf"^namespace {namespace}$", text, re.MULTILINE)
    assert len(re.findall(r"^  sorry$", text, re.MULTILINE)) == len(expected)
    assert not re.search(r"^axiom ", text, re.MULTILINE)

manifest = json.loads((lean / "lake-manifest.json").read_text())
pins = {p["name"]: p["rev"] for p in manifest["packages"]}
assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()
print(f"Checked {len(expected)} draft targets and {len(pins)} pinned package revisions.")
