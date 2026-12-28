"""Check source, challenge and theorem registry alignment."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
project = lean / "LocalBioNJ"
palomar = lean / "palomar" / "LocalBioNJ"
formalization = json.loads((palomar / "formalization.yaml").read_text())
config = json.loads((palomar / "comparator.json").read_text())
assert [item["lean"] for item in formalization["alignment"]["statements"]] == config["theorem_names"]
expected = [name.split(".")[-1] for name in config["theorem_names"]]
signed = r"^theorem ([\s\S]+?) := by\n"
challenge = (palomar / "Challenge.lean").read_text()
challenge_signatures = re.findall(signed, challenge, re.MULTILINE)
assert [sig.split()[0] for sig in challenge_signatures] == expected
solution = (palomar / "Solution.lean").read_text()
proved = set()
for module in re.findall(r"^import LocalBioNJ\.(\w+)$", solution, re.MULTILINE):
    source = (project / f"{module}.lean").read_text()
    assert not re.search(r"\b(sorry|admit)\b|^axiom\s", source, re.MULTILINE)
    proved.update(re.findall(signed, source, re.MULTILINE))
assert set(challenge_signatures) <= proved
manifest = json.loads((lean / "lake-manifest.json").read_text())
pins = {p["name"]: p["rev"] for p in manifest["packages"]}
assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()
print("Lean source, challenge and registry declarations agree.")
