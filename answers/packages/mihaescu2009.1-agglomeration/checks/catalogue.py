"""Check the theorem registry and dependency pins."""

import json
import re
from pathlib import Path


root = Path(__file__).resolve().parents[1]
lean = root / "lean"
palomar = lean / "palomar" / "SafeAgglomeration"
formalization = (palomar / "formalization.yaml").read_text()
comparator = json.loads((palomar / "comparator.json").read_text())
expected = comparator["theorem_names"]
assert re.findall(r"^    lean: (\S+)$", formalization, re.MULTILINE) == expected
for filename in [lean / "SafeAgglomeration" / "Main.lean", palomar / "Challenge.lean"]:
    text = filename.read_text()
    names = re.findall(r"^theorem (\w+)", text, re.MULTILINE)
    assert [name.split(".")[1] for name in expected] == names
    assert re.search(r"^namespace SafeAgglomeration$", text, re.MULTILINE)
    assert len(re.findall(r"^  sorry$", text, re.MULTILINE)) == (
        len(expected) if filename.name == "Challenge.lean" else 0
    )
    assert not re.search(r"^axiom ", text, re.MULTILINE)
assert (palomar / "Solution.lean").read_text() == "module\n\npublic import SafeAgglomeration.Main\n"

manifest = json.loads((lean / "lake-manifest.json").read_text())
pins = {p["name"]: p["rev"] for p in manifest["packages"]}
assert all(re.fullmatch(r"[a-f0-9]{40}", pin) for pin in pins.values())
assert f'rev = "{pins["mathlib"]}"' in (lean / "lakefile.toml").read_text()
print("The theorem registry and dependency pins agree.")
