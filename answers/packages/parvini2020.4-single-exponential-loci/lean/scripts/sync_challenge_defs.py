"""Check copied definitions, statement signatures, and source-only proof hygiene."""
import argparse
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
parser.parse_args()
root = Path(__file__).resolve().parents[1]
paths = [root / "LocusColor/Defs.lean",
         root / "palomar/LocusColor/Challenge.lean",
         root / "palomar/LocusColor/Solution.lean"]


def shared(path):
    return path.read_text().split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0]


assert shared(paths[0]) == shared(paths[1]) == shared(paths[2])
config = json.loads((root / "palomar/LocusColor/comparator.json").read_text())
main = (root / "LocusColor/Main.lean").read_text()
for full in config["theorem_names"]:
    name = full.split(".")[-1]
    texts = [main, paths[1].read_text(), paths[2].read_text()]
    for source in texts:
        assert len(re.findall(r"^theorem " + name + r"\b", source, re.M)) == 1, name
    pattern = r"^theorem " + name + r"\b(?:(?!^theorem ).)*? := by"
    signatures = [re.search(pattern, x, re.M | re.S).group(0) for x in texts]
    assert signatures[0] == signatures[1] == signatures[2], name
for path in [paths[0], root / "LocusColor/Main.lean", paths[2]]:
    source = path.read_text()
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source), path
    assert not re.search(r"^import .*Challenge", source, re.M), path
print(json.dumps({"status": "passed", "targets": len(config["theorem_names"]),
                  "shared_definitions": "identical",
                  "signatures": "identical",
                  "proof_holes_outside_challenge": 0,
                  "compiled": False}, indent=2))
