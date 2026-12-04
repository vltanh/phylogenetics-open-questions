"""Regenerate standalone challenge and solution targets from the Lean draft."""
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "YuleDaughterLimits"
challenge_namespace = theory + "Challenge"
defs = (lean / theory / "Defs.lean").read_text()
main = (lean / theory / "Main.lean").read_text()
definitions = defs.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
theorems = main.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
directory = lean / "palomar" / theory
challenge = (
    "import Mathlib\n\nset_option autoImplicit false\n\nopen scoped BigOperators\nopen MeasureTheory\n\n"
    f"namespace {challenge_namespace}\n{definitions}{theorems}end {challenge_namespace}\n"
)
solution = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\nopen scoped BigOperators\nopen MeasureTheory\n\n"
    f"namespace {challenge_namespace}\n\nopen {theory}\n{theorems}end {challenge_namespace}\n"
)
for filename, content in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    target = directory / filename
    target.write_text(content)
