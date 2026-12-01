"""Check standalone source structure and exact agreement of the six signatures."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
library = lean / "CappedRF"
bundle = lean / "palomar/CappedRF"


def signatures(path):
    return re.findall(r"^(theorem\s+\w+.*?) :=", path.read_text(), flags=re.M | re.S)


defs = (library / "Defs.lean").read_text()
challenge = (bundle / "Challenge.lean").read_text()
assert challenge.startswith(defs)
sigs = signatures(library / "Results.lean")
assert sigs == signatures(bundle / "Challenge.lean") == signatures(bundle / "Solution.lean")
assert len(sigs) == 6
targets = json.loads((bundle / "comparator.json").read_text())["theorem_names"]
assert targets == ["CappedRFChallenge." + s.split()[1] for s in sigs]
assert (library / "Results.lean").read_text().count("\n  sorry\n") == len(sigs)
assert challenge.count("\n  sorry\n") == len(sigs)
assert all(f.read_text().startswith("module\n") for f in lean.rglob("*.lean"))
assert (root / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
print("Shared split definitions, six matching signatures and targets, six library holes, PDF header")
