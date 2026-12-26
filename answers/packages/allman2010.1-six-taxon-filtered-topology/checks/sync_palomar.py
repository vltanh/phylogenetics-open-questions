"""Synchronize the independent Challenge and matching Solution from the draft library."""

from argparse import ArgumentParser
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "FilteredTopology/Model.lean").read_text()
results = (ROOT / "FilteredTopology/Results.lean").read_text()
targets = {}
for label in ("QUARTET", "RECOVERY", "COLLISION"):
    snippet = results.split(f"-- BEGIN {label} TARGET\n", 1)[1]
    name_and_type = snippet.split(f"-- END {label} TARGET\n", 1)[0]
    name = re.search(r"^theorem (\w+)", name_and_type, re.MULTILINE)[1]
    targets[name] = name_and_type

opening = "namespace FilteredTopologyChallenge\n\nopen FilteredTopology\n\n"
closing = "\nend FilteredTopologyChallenge\n"
calls = {
    "quartet_ranks": "FilteredTopology.quartet_ranks t p ht hp leaves a b hab",
    "topology_recovery": "FilteredTopology.topology_recovery hn hk t t' p p' ht ht' hp hp' heq",
    "five_leaf_collision": "FilteredTopology.five_leaf_collision",
}
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in targets.values()) + closing
solution = ("module\n\npublic import FilteredTopology.Results\n\npublic section\n\n" +
            opening + "\n".join(s + "  exact " + calls[name] + "\n"
                                 for name, s in targets.items()) + closing)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/FilteredTopology" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(targets)} draft theorem signatures in the Challenge and Solution.")
