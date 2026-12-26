"""Regenerate standalone challenge and solution targets from the Lean draft."""
from pathlib import Path
import re
import json

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "SteacSaturation"
challenge_namespace = theory + "Challenge"
defs = (lean / theory / "Defs.lean").read_text()
main = (lean / theory / "Main.lean").read_text()
definitions = defs.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
theorems = main.split(f"namespace {theory}\n", 1)[1].rsplit(f"end {theory}", 1)[0]
directory = lean / "palomar" / theory
signatures = re.findall(r"^(/-- [^\n]+ -/\ntheorem [\s\S]+? := by)\n", theorems, re.M)
targets = json.loads((directory / "comparator.json").read_text())["theorem_names"]
names = [challenge_namespace + "." + sig.split("\ntheorem ", 1)[1].split()[0] for sig in signatures]
if names != targets:
    raise ValueError("The source signatures and Comparator targets must agree")
skeleton = "\n" + "".join(sig + "\n  sorry\n\n" for sig in signatures)
challenge = (
    "import Mathlib\n\nset_option autoImplicit false\n\nopen scoped BigOperators\n\n"
    f"namespace {challenge_namespace}\n{definitions}{skeleton}end {challenge_namespace}\n"
)
solution = (
    f"import {theory}.Defs\n\nset_option autoImplicit false\n\nopen scoped BigOperators\n\n"
    f"namespace {challenge_namespace}\n\nopen {theory}\n{theorems}end {challenge_namespace}\n"
)
for filename, content in (("Challenge.lean", challenge), ("Solution.lean", solution)):
    target = directory / filename
    target.write_text(content)
