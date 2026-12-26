"""Generate Challenge, Solution and the proof axiom audit."""

import re
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "BHRate"
results = (lean / theory / "Results.lean").read_text()
declarations = re.findall(r"^theorem .*? := by", results, re.MULTILINE | re.DOTALL)
assert all("\n\n" not in statement for statement in declarations)
assert len(declarations) == len(re.findall(r"^theorem ", results, re.MULTILINE))
names = [f"{theory}.{statement.split()[1]}" for statement in declarations]
header = f"""module

public import {theory}.Defs

public section

open scoped BigOperators Matrix

namespace {theory}

"""
palomar = lean / "palomar" / theory
(palomar / "Challenge.lean").write_text(
    header + "\n\n".join(statement + "\n  sorry" for statement in declarations) +
    f"\n\nend {theory}\n"
)
(palomar / "Solution.lean").write_text(results)
scripts = lean / "scripts"
scripts.mkdir(exist_ok=True)
(scripts / "Audit.lean").write_text(
    f"module\n\nimport {theory}.Solution\n\n" +
    "".join(f"#print axioms {name}\n" for name in names)
)
