"""Check the theorem statements and shared definitions of both interfaces."""

import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
NAME = "HybridConsistency"
INTERFACE = ROOT / "palomar" / NAME


def headers(source):
    rows = re.findall(r"^theorem (\w+)\b(.*?) := by\n", source, re.M | re.S)
    assert len(rows) == len(re.findall(r"^theorem ", source, re.M))
    assert len(dict(rows)) == len(rows)
    return {name: " ".join(header.split()) for name, header in rows}


def check():
    challenge = (INTERFACE / "Challenge.lean").read_text()
    solution = (INTERFACE / "Solution.lean").read_text()
    config = json.loads((INTERFACE / "comparator.json").read_text())
    prefix = NAME + "Challenge."
    targets = headers(challenge)
    assert list(targets) == [t.removeprefix(prefix) for t in config["theorem_names"]]
    assert targets == headers(solution)
    definitions = (ROOT / NAME / "Defs.lean").read_text()
    common = definitions.split("-- BEGIN SHARED DEFINITIONS\n")[1].split("-- END SHARED DEFINITIONS")[0]
    assert common in challenge
    records = json.loads((ROOT.parent / "checks/target-map.json").read_text())
    assert [row["target"] for row in records] == list(targets)
    for row in records:
        src = ROOT / NAME / (row["module"] + ".lean")
        header = headers(src.read_text())[row["source"]]
        # Internal proofs may omit a name from the proof term.
        assert header.replace("(_hf :", "(hf :").replace("(_ht0 :", "(ht0 :") == targets[row["target"]]
    print("Challenge, Solution, library signatures and shared definitions agree.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check statement correspondence")
    parser.parse_args()
    check()
