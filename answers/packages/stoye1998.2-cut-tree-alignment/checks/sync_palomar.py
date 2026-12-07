"""Generate the exact theorem interfaces and axiom audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "CutTreeAlignment"
namespace = "CutTreeAlignmentChallenge"
palomar = lean / "palomar" / theory
modules = ("Main",)
source = "\n".join((lean / theory / f"{module}.lean").read_text() for module in modules)
declarations = re.findall(r"^(theorem (\w+)[\s\S]*?) := by", source, re.MULTILINE)
header = (
    f"module\n\npublic import {theory}.Defs\n\npublic section\n\n"
    f"namespace {namespace}\n\nopen scoped BigOperators\nopen CutTreeAlignment\n\n"
    "variable {k q : ℕ} {A V : Type*} [Fintype A] [Fintype V]\n"
    "variable (T : LeafGraph k V) (metric : SymbolMetric A)\n\n"
)
statements = "\n\n".join(statement + " := by\n  sorry" for statement, _ in declarations)
(palomar / "Challenge.lean").write_text(header + statements + f"\n\nend {namespace}\n")
(palomar / "Solution.lean").write_text(
    "module\n\n" + "".join(f"public import {theory}.{module}\n" for module in modules)
)
targets = [f"{namespace}.{name}" for _, name in declarations]
config_path = palomar / "comparator.json"
config = json.loads(config_path.read_text())
config["theorem_names"] = targets
config_path.write_text(json.dumps(config, indent=2) + "\n")
audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
audit.write_text("".join(f"import {theory}.{module}\n" for module in modules) + "\n"
                 + "".join(f"#print axioms {target}\n" for target in targets))
