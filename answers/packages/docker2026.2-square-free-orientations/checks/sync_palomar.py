"""Generate the statement-only Challenge from the scoped Lean declarations."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "SquareFreeOrientation"
directory = lean / "palomar" / theory
main = (lean / theory / "Main.lean").read_text()
config = json.loads((directory / "comparator.json").read_text())
declarations = []
for full_name in config["theorem_names"]:
    namespace, name = full_name.split(".")
    if namespace != theory:
        raise ValueError(f"Unexpected declaration namespace {namespace}")
    declaration = re.search(rf"^theorem {name}\b[\s\S]+?(?: := by\n| :=\n)", main, flags=re.M)
    if declaration is None:
        raise ValueError(f"Missing theorem {name}")
    statement = declaration.group().split(" :=", 1)[0]
    declarations.append(statement + " := by\n  sorry\n\n")
challenge = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\n"
    f"open scoped BigOperators\n\nnamespace {theory}\n\n"
    + "".join(declarations)
    + f"end {theory}\n"
)
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(f"import {theory}.Main\n")
