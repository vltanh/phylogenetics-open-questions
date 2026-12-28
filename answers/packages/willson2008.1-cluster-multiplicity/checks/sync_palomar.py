"""Generate the challenge statements, Comparator targets and kernel audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "ClusterMultiplicity"
modules = ("Main", "Sharp")
signatures = {}
for module in modules:
    text = (lean / theory / f"{module}.lean").read_text()
    pattern = r"^(?:(omit [^\n]+ in\n))?(?:/--(?:(?!-/)[\s\S])*-/\n)?theorem ([\s\S]+?) := by\n"
    for omit, signature in re.findall(pattern, text, re.MULTILINE):
        signatures[signature.split()[0]] = f"{omit}theorem {signature}"
names = (
    "cluster_inclusion", "site_origin", "ancestral_state", "root_cluster",
    "recover_clusters", "recover_arcs_labels", "site_from_observation",
    "complete_support_origin", "markers_iff_frequency", "recognition_iff",
    "strict_threshold_sharp",
)
directory = lean / "palomar" / theory
header = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\n"
    f"noncomputable section\n\nnamespace {theory}\n\n"
    "variable {X V : Type} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]\n\n"
)
challenge = "\n\n".join(f"{signatures[name]} := by\n  sorry" for name in names)
(directory / "Challenge.lean").write_text(header + challenge + f"\n\nend {theory}\n")
(directory / "Solution.lean").write_text("".join(f"import {theory}.{name}\n" for name in modules))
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
