"""Generate the challenge statements, Comparator targets and kernel audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "SparsePuzzling"
main = (lean / theory / "Main.lean").read_text()
signatures = re.findall(r"^theorem ([\s\S]+?) := by\n", main, re.MULTILINE)
names = [signature.split()[0] for signature in signatures]
directory = lean / "palomar" / theory
header = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\n"
    f"open scoped BigOperators NNReal ENNReal\n\nnoncomputable section\n\nnamespace {theory}\n\n"
)
challenge = "\n\n".join(f"theorem {signature} := by\n  sorry" for signature in signatures)
(directory / "Challenge.lean").write_text(header + challenge + f"\n\nend {theory}\n")
(directory / "Solution.lean").write_text(f"import {theory}.Main\n")
config = {
    "challenge_module": f"{theory}.Challenge",
    "solution_module": f"{theory}.Solution",
    "theorem_names": [f"{theory}.{name}" for name in names],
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
