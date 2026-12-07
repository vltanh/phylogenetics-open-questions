"""Generate the scoped Challenge from the Solution interface."""

import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean/palomar/CaterpillarMetrics"
solution = (root / "Solution.lean").read_text()
header, theorems = solution.split("\ntheorem ", 1)
declarations = re.findall(r"^(theorem (\w+)[\s\S]*?) :=\n", "theorem " + theorems, re.M)
challenge_header = "\n".join(
    line for line in header.splitlines()
    if not line.startswith("public import CaterpillarMetrics.")
).replace("module\n", "module\npublic import CaterpillarMetrics.Defs\n", 1)
statements = "\n\n".join(statement + " := by\n  sorry" for statement, _ in declarations)
namespace = "CaterpillarMetricsChallenge"
(root / "Challenge.lean").write_text(challenge_header + "\n\n" + statements + f"\n\nend {namespace}\n")
path = root / "comparator.json"
config = json.loads(path.read_text())
config["theorem_names"] = [f"{namespace}.{name}" for _, name in declarations]
path.write_text(json.dumps(config, indent=2) + "\n")
