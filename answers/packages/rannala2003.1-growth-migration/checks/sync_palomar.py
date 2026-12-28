"""Generate the Comparator interfaces from the public proof declarations."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "GrowthMigration"
directory = lean / "palomar" / theory
source = "\n".join((lean / theory / name).read_text() for name in ("Core.lean", "Refresh.lean"))
declarations = re.findall(
    r"^((?:omit [^\n]+ in\n)?theorem (\w+)[\s\S]*?) := by", source, re.MULTILINE
)

challenge = f"""module

public import {theory}.Defs

set_option autoImplicit false

public section

namespace {theory}

universe u

open scoped BigOperators
open MeasureTheory Set
open scoped ENNReal
universe uHistory

variable {{History : Type uHistory}} [MeasurableSpace History]

"""
challenge += "\n\n".join(statement + " := by\n  sorry" for statement, _ in declarations)
challenge += f"\n\nend {theory}\n"
(directory / "Challenge.lean").write_text(challenge)
(directory / "Solution.lean").write_text(f"module\n\npublic import {theory}.Refresh\n")

names = [f"{theory}.{name}" for _, name in declarations]
config_path = directory / "comparator.json"
config = json.loads(config_path.read_text())
config["theorem_names"] = names
config_path.write_text(json.dumps(config, indent=2) + "\n")

audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
audit.write_text(f"import {theory}.Refresh\n\n" + "".join(f"#print axioms {name}\n" for name in names))
