"""Generate the Palomar challenge, solution entry point, and axiom audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "LocalBioNJ"
modules = ("Main", "Scoring", "Quartet", "Sharp")
exports = {
    "split_score", "reciprocal_basin", "bioWeight_minimizes", "true_cherry_row_of_cut",
    "protected_starts_bound", "quartet_guard_certificate", "quartet_guard_exact_sound",
    "quartet_guard_of_resolved", "six_leaf_false_basin",
}
signatures = []
for module in modules:
    text = (lean / theory / f"{module}.lean").read_text()
    signatures.extend(signature for signature in re.findall(r"^theorem ([\s\S]+?) := by\n", text, re.MULTILINE)
                      if signature.split()[0] in exports)
names = [signature.split()[0] for signature in signatures]
assert set(names) == exports
palomar = lean / "palomar" / theory
header = f"import {theory}.Defs\n\nset_option autoImplicit false\n\nopen scoped BigOperators\n\nnamespace {theory}\n\n"
stubs = "\n\n".join(f"theorem {signature} := by\n  sorry" for signature in signatures)
(palomar / "Challenge.lean").write_text(header + stubs + f"\n\nend {theory}\n")
(palomar / "Solution.lean").write_text("".join(f"import {theory}.{module}\n" for module in modules))
config = {
    "challenge_module": f"{theory}.Challenge",
    "solution_module": f"{theory}.Solution",
    "theorem_names": [f"{theory}.{name}" for name in names],
    "definition_names": [],
    "enable_nanoda": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
}
(palomar / "comparator.json").write_text(json.dumps(config, indent=2) + "\n")
audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
lines = [f"import {theory}.Solution", ""] + [f"#print axioms {name}" for name in config["theorem_names"]]
audit.write_text("\n".join(lines) + "\n")
