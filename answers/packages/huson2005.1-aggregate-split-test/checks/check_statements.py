"""Compare target declarations against the audited library, Challenge and Solution."""

from pathlib import Path
import json
import re
import subprocess
import sys


lean = Path(__file__).resolve().parents[1] / "lean"
subprocess.run([sys.executable, "-B", "scripts/sync_targets.py", "--check"], cwd=lean, check=True)
palomar = lean / "palomar/AggregateSplits"
cfg = json.loads((palomar / "comparator.json").read_text())


def signatures(role):
    source = (palomar / (role + ".lean")).read_text()
    return re.findall(r"^theorem (\w+)([\s\S]*?) := by\n", source, re.M)


challenge = signatures("Challenge")
assert challenge == signatures("Solution")
assert cfg["theorem_names"] == ["AggregateSplitsTarget." + name for name, _ in challenge]
print("Challenge and Solution have the same statements in Comparator order.")
