"""Build local Comparator declarations from the public proof modules."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "DinucleotideChanges"
modules = ("Main", "Alias")
directory = lean / "palomar" / theory
declarations = []
for module in modules:
    source = (lean / theory / f"{module}.lean").read_text()
    declarations.extend(re.findall(r"^(theorem (\w+)[\s\S]*?) := by", source, re.M))

challenge = f"""module

public import {theory}.Defs

set_option autoImplicit false

public section

open scoped BigOperators Matrix.Norms.Operator
open NormedSpace

namespace {theory}

"""
challenge += "\n\n".join(text + " := by\n  sorry" for text, _ in declarations)
challenge += f"\n\nend {theory}\n"
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(
    "module\n\n" + "".join(f"public import {theory}.{module}\n" for module in modules)
)

names = [f"{theory}.{name}" for _, name in declarations]
config_path = directory / "comparator.json"
config = json.loads(config_path.read_text())
config["theorem_names"] = names
config_path.write_text(json.dumps(config, indent=2) + "\n")

audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
audit.write_text(f"import {theory}.Solution\n\n" + "".join(f"#print axioms {name}\n" for name in names))
