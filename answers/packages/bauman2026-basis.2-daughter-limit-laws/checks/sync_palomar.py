"""Write the Comparator interfaces and axiom audit from the Lean theorems."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "YuleDaughterLimits"
namespace = theory + "Challenge"
main = (lean / theory / "Main.lean").read_text()
signatures = re.findall(r"^theorem ([\s\S]+?) := by\n", main, re.MULTILINE)
names = [signature.split()[0] for signature in signatures]

directory = lean / "palomar" / theory
header = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\n"
    f"open scoped BigOperators\n\nnamespace {namespace}\n\nopen {theory}\n\n"
)
challenge = "\n\n".join(f"theorem {signature} := by\n  sorry" for signature in signatures)
(directory / "Challenge.lean").write_text(header + challenge + f"\n\nend {namespace}\n")

arguments = {
    "solve_transfer": "a x ha hx recurrence",
    "expectation_split": "trees n f hn",
    "expectation_one": "trees n hn",
    "expectation_total": "trees g n hn",
    "covariance_total": "trees g k n hn",
    "transfer_tail": "b t K ht tail n hn",
    "four_leaves": "trees",
}
aliases = "\n\n".join(
    f"theorem {signature} :=\n  {theory}.{name} {arguments[name]}"
    for signature, name in zip(signatures, names, strict=True)
)
solution = header.replace(f"{theory}.Defs", f"{theory}.Main") + aliases
(directory / "Solution.lean").write_text(solution + f"\n\nend {namespace}\n")

config = {
    "challenge_module": f"{theory}.Challenge",
    "solution_module": f"{theory}.Solution",
    "theorem_names": [f"{namespace}.{name}" for name in names],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
(directory / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
lines = ["import " + config["solution_module"], ""] + [
    f"#print axioms {name}" for name in config["theorem_names"]
]
audit.write_text("\n".join(lines) + "\n")
