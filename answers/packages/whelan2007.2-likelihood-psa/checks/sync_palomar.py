"""Generate the challenge interfaces and Solution entry point."""
import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
main = (lean / "PSASampling" / "Main.lean").read_text()
signatures = re.findall(r"(?ms)^theorem (\w+)(.*?) := by", main)
directory = lean / "palomar" / "PSASampling"
config = json.loads((directory / "comparator.json").read_text())
assert ["PSASamplingChallenge." + name for name, _ in signatures] == config["theorem_names"]
header = """import PSASampling.Defs

set_option autoImplicit false

open scoped BigOperators
open Finset PSASampling

namespace PSASamplingChallenge

"""
challenge = header + "\n".join(
    f"theorem {name}{statement} := by\n  sorry\n" for name, statement in signatures
) + "\nend PSASamplingChallenge\n"
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text("import PSASampling.Main\n")
