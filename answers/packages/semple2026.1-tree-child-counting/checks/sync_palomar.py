"""Regenerate standalone challenge and solution targets from the Lean draft."""
from pathlib import Path

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "DisplayCount"
challenge_namespace = theory + "Challenge"
defs = (lean / theory / "Defs.lean").read_text()
main = (lean / theory / "Main.lean").read_text()
definitions = defs.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
theorems = main.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
directory = lean / "palomar" / theory
options = "set_option autoImplicit false\n\nopen scoped BigOperators\n\n@[expose] public section\n\n"
claims = f"namespace {challenge_namespace}\n\nopen {theory}\n{theorems}end {challenge_namespace}\n"
challenge = (
    "module\n\npublic import Mathlib\n\n"
    "/-! A graph is simple and has vertex set the first G.order natural numbers.\n"
    "Each displayed tree of the constructed network is encoded by its labelled leaf clusters.\n"
    "The final two claims give the exact count and the recovery of the graph coefficients. -/\n\n"
    f"{options}namespace {theory}\n{definitions}end {theory}\n\n{claims}"
)
solution = f"module\n\npublic import {theory}.Defs\n\n{options}{claims}"
for filename, content in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    target = directory / filename
    target.write_text(content)
