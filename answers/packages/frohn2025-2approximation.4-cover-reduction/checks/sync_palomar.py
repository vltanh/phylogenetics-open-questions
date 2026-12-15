"""Generate the exact theorem interfaces and axiom audit."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "CoverTransfer"
namespace = "CoverTransfer"
palomar = lean / "palomar" / theory
modules = ("Main", "Paths", "Recovery", "Layers", "Colour", "Linear", "Optimum", "Boundary")
source = "\n".join((lean / theory / f"{module}.lean").read_text() for module in modules)
declarations = re.findall(r"^(theorem (\w+)[\s\S]*?) := by", source, re.MULTILINE)
header = (
    f"module\n\npublic import {theory}.Formula\npublic import {theory}.Schedule\n\npublic section\n\n"
    f"namespace {namespace}\nopen Finset\nopen scoped Classical\n\n"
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
imports = sorted(f"{theory}.{file.stem}" for file in (lean / theory).glob("*.lean"))
imports.append(f"{theory}.Solution")
contents = audit.read_text()
contents = re.sub(r"(?:import all [^\n]+\n)+",
                  "".join(f"import all {name}\n" for name in imports), contents)
for variable, names in (("included", imports), ("required", targets)):
    term = "[" + ", ".join(chr(96) + name for name in names) + "]"
    prefix = f"  let {variable} : List Name := "
    contents = re.sub(prefix + r"[^\n]*", prefix + term, contents)
audit.write_text(contents)
