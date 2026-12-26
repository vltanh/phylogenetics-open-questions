"""Synchronize the verified declarations and the Comparator interfaces."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "AlignmentFields"
namespace = "AlignmentFieldsChallenge"
palomar = lean / "palomar" / theory
main = (lean / theory / "Main.lean").read_text()
declarations = re.findall(r"^(theorem (\w+)[\s\S]*?) := by", main, re.MULTILINE)
challenge = (
    f"module\n\npublic import {theory}.Defs\n\npublic section\n\n"
    f"open {theory}\nopen scoped BigOperators\n\nnamespace {namespace}\n\n"
)
challenge += "\n\n".join(statement + " := by\n  sorry" for statement, _ in declarations)
(palomar / "Challenge.lean").write_text(challenge + f"\n\nend {namespace}\n")
(palomar / "Solution.lean").write_text(f"module\n\npublic import {theory}.Main\n")
targets = [f"{namespace}.{name}" for _, name in declarations]
config_path = palomar / "comparator.json"
config = json.loads(config_path.read_text())
config["theorem_names"] = targets
config_path.write_text(json.dumps(config, indent=2) + "\n")
audit = lean / "scripts" / "Audit.lean"
audit.parent.mkdir(exist_ok=True)
audit.write_text(f"import {theory}.Main\n\n" + "".join(f"#print axioms {target}\n" for target in targets))
