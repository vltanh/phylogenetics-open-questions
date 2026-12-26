"""Build the local Comparator interface from the registered Lean proofs."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "ShortLocusSummary"
directory = lean / "palomar" / theory

targets = {
    "Main": ("mode_equivalence", "eventual_mode", "sharp_margin"),
    "Rooting": ("rooting_preserves_law",),
    "Concentration": ("sample_margin",),
    "Transfer": ("infer_law_normalized", "cfn_schedule_error"),
    "Margin": ("recovery_margin",),
}

declarations = {}
for module, names in targets.items():
    source = (lean / theory / f"{module}.lean").read_text()
    for name in names:
        declarations[name] = re.search(
            rf"^theorem {name}\b[\s\S]*?(?= :=\n?\s*(?:by|\w))", source, re.M
        ).group()

challenge = f"""module

public import {theory}.Defs

set_option autoImplicit false

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace {theory}

"""
challenge += "\n\n".join(declaration + " := by\n  sorry" for declaration in declarations.values())
challenge += f"\n\nend {theory}\n"
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(
    "module\n\n" + "".join(f"public import {theory}.{module}\n" for module in targets)
)

names = [f"{theory}.{name}" for name in declarations]
config_path = directory / "comparator.json"
config = json.loads(config_path.read_text())
config["theorem_names"] = names
config_path.write_text(json.dumps(config, indent=2) + "\n")

audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
audit.write_text(f"import {theory}.Solution\n\n" + "".join(f"#print axioms {name}\n" for name in names))
