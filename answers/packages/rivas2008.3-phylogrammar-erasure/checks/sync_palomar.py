"""Generate the challenge interface from the public theorem statements."""

import json
from pathlib import Path
import re


root = Path(__file__).resolve().parents[1]
theory = "PhyloGrammar"
lean = root / "lean"
directory = lean / "palomar" / theory
source = (lean / theory / "Main.lean").read_text()
declarations = re.findall(
    r"^((?:(?:include finiteN in|omit \[Fintype N\] in)\n)?theorem ([a-z_]+)[\s\S]*?) := by", source, re.MULTILINE
)
challenge = f"""module

public import {theory}.Model

public section

open scoped BigOperators Matrix

namespace {theory}

variable {{N R Γ : Type*}} {{d : ℕ}}
  [finiteN : Fintype N] [DecidableEq N] [Fintype R] [DecidableEq Γ]

"""
challenge += "\n\n".join(statement + " := by\n  sorry" for statement, _ in declarations)
challenge += f"\n\nend {theory}\n"
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(f"module\n\npublic import {theory}.Main\n")

config = directory / "comparator.json"
record = json.loads(config.read_text())
record["theorem_names"] = [f"{theory}.{name}" for _, name in declarations]
config.write_text(json.dumps(record, indent=2) + "\n")
(directory / "target_modules.json").write_text(
    json.dumps({name: "Solution" for _, name in declarations}, indent=2) + "\n"
)
