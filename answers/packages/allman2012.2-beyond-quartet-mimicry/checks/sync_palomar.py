"""Synchronize the independent Lean Challenge and Solution statements."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "QuartetMimicry/Model.lean").read_text()
results = (ROOT / "QuartetMimicry/Results.lean").read_text()
calls = {
    "ATTACH": "stationary_attachment π weight κ target hp hLaw",
    "GLUE": "independent_attachment backbone weight kernel target hLaw",
    "SEED": "rational_quartet_seed",
    "SIX": "six_leaf_four_classes",
    "GRID": "grid_moment_inverse lo hi z hGrid A",
    "COLLAPSE": "collapsed_skeleton_moment p R A",
    "GENERAL": "arbitrary_resolved_mimicry p hp hn R S hR hS anchor center hCenter",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(
        f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = ("namespace QuartetMimicryChallenge\n\nopen QuartetMimicry\n"
           "open scoped BigOperators\n\nvariable {n : ℕ}\n\n")
closing = "\nend QuartetMimicryChallenge\n"
challenge = model + "\n" + opening + "\n".join(
    statement + "  sorry\n" for statement in statements.values()) + closing
solution = ("module\n\npublic import QuartetMimicry.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact QuartetMimicry." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/QuartetMimicry" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
