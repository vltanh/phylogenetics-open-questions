"""Synchronize the standalone Lean Challenge and Solution signatures."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "LikelihoodMST/Model.lean").read_text()
results = (ROOT / "LikelihoodMST/Results.lean").read_text()
calls = {
    "FINNER": "read_two w hw E S hE hS",
    "CYCLE": "cyclic_probability hm hr T p hT hp",
    "APPROX": "entropy_mst_approximation hm hk hr A G hG",
    "SHARP": "singleton_sharpness m r hm hr",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = "namespace LikelihoodMSTChallenge\n\nopen LikelihoodMST Filter\nopen scoped BigOperators\n\n"
closing = "\nend LikelihoodMSTChallenge\n"
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in statements.values()) + closing
solution = ("module\n\npublic import LikelihoodMST.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact LikelihoodMST." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/LikelihoodMST" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
