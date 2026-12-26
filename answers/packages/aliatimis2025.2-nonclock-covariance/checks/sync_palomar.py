"""Generate the Comparator interfaces from the public proof declarations."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "NonclockCovariance"
directory = lean / "palomar" / theory
source = (lean / theory / "Main.lean").read_text()
declarations = re.findall(r"^(theorem ([a-z_]+)[\s\S]*?) := by", source, re.MULTILINE)

challenge = f"""module

public import {theory}.Defs

public section

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace {theory}

"""
challenge += "\n\n".join(statement + " := by\n  sorry" for statement, _ in declarations)
challenge += f"\n\nend {theory}\n"
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(f"module\n\npublic import {theory}.Main\n")

config_path = directory / "comparator.json"
config = json.loads(config_path.read_text())
config["theorem_names"] = [f"{theory}.{name}" for _, name in declarations]
config_path.write_text(json.dumps(config, indent=2) + "\n")
