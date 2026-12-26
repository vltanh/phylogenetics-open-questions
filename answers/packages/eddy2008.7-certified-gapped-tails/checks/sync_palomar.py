"""Synchronize the Challenge and Solution with the public GappedTails statements."""
import json
import re
import sys
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
directory = lean / "palomar/GappedTails"
defs = (lean / "GappedTails/Defs.lean").read_text()
main = (lean / "GappedTails/Main.lean").read_text()
arguments = {
    "lattice_language": "hb k C θ hC",
    "binary_null_encoding": "decode event",
    "rounding_path": "hq xs positive",
    "rounding_tail": "r q D hq hr eligible factors s h",
    "normalized_incidence": "H hθ envelope",
    "importance_identity": "H hθ nonzero",
    "exact_thinning": "H hθ nonzero event subevent",
    "clause_forward_identity": "hm F η x",
    "global_reduction": "hm F x",
    "glocal_reduction": "hm F h₀ h₁ x",
    "conditioning_perturbation": "cpos epos small a_nonneg a_le closeness closeness'",
}
names = json.loads((directory / "comparator.json").read_text())["theorem_names"]
header = "namespace GappedTailsChallenge\n\nopen GappedTails\nopen scoped BigOperators\n\n"
challenge = defs.rstrip() + "\n\n" + header
solution = "import GappedTails.Main\n\nset_option autoImplicit false\n\n" + header
for name in names:
    key = name.split(".")[-1]
    statement = re.search(rf"^theorem {key}\b.*? := by\n", main, re.M | re.S)
    if not statement:
        sys.exit(f"Missing declaration {key}")
    signature = statement.group().removesuffix(" by\n").replace("(_hθ :", "(hθ :")
    challenge += signature + " by\n  sorry\n\n"
    solution += signature + f"\n  GappedTails.{key} {arguments[key]}\n\n"
for filename, content in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    content += "end GappedTailsChallenge\n"
    target = directory / filename
    if "--check" in sys.argv:
        if content != target.read_text():
            sys.exit(f"{filename} differs from the library")
    else:
        target.write_text(content)
