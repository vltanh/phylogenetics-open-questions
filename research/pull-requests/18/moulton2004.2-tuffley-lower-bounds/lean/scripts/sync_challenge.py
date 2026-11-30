"""Check the independent challenge definitions and exact theorem statements."""
from pathlib import Path
import argparse
import json
import re

base = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
parser.parse_args()
definitions = (base / "Tuffley/Defs.lean").read_text()
challenge = (base / "palomar/Tuffley/Challenge.lean").read_text()
solution = (base / "palomar/Tuffley/Solution.lean").read_text()
assert challenge.startswith(definitions + "\nnamespace TuffleyChallenge"), "Definitions differ"
config = json.loads((base / "palomar/Tuffley/comparator.json").read_text())
for full_name in config["theorem_names"]:
    name = full_name.split(".")[-1]
    def header(text):
        start = text.index("theorem " + name)
        end = text.index(" :=", start)
        return re.sub(r"\s+", " ", text[start:end]).strip()
    assert header(challenge) == header(solution), f"Statement differs: {name}"
assert "sorry" not in solution, "Solution has a proof hole"
print(f"PASS: shared definitions and {len(config['theorem_names'])} identical statements")
