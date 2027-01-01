"""Check agreement between the independent problem and the proved signatures."""

import json
from pathlib import Path
import re
import subprocess
import sys

project = Path(__file__).resolve().parents[1] / "lean"
subprocess.run([sys.executable, "-B", project / "scripts/sync_challenge_defs.py", "--check"],
               check=True)
folder = project / "palomar/ContinuousLikelihood"
namespace = "ContinuousLikelihoodChallenge"
start = "namespace " + namespace + "\n"
challenge = (folder / "Challenge.lean").read_text().split(start, 1)[1]
solution = (folder / "Solution.lean").read_text().split(start, 1)[1]
config = json.loads((folder / "comparator.json").read_text())
expected = [namespace + "." + name for name in re.findall(r"^theorem (\w+)", solution, re.M)]
if not expected or config["theorem_names"] != expected:
    raise SystemExit("Comparator targets differ from the solution theorems")
statements, count = re.subn(r" := by\n  exact [^\n]+", " := by\n  sorry", solution)
if count != len(expected) or challenge != statements:
    raise SystemExit("Challenge and solution signatures differ")
print("Challenge signatures and Comparator targets match the solution")
