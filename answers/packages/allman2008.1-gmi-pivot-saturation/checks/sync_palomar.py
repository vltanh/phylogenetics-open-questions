"""Generate or check independent Challenge and matching Solution sources."""

from argparse import ArgumentParser
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
model = (root / "GMIPivot/Model.lean").read_text()
results = (root / "GMIPivot/Results.lean").read_text()
targets = {}
for label in ("CROSS", "COMPLETE", "SATURATION"):
    target = results.split(f"-- BEGIN {label} TARGET\n", 1)[1]
    signature = target.split(f"-- END {label} TARGET\n", 1)[0]
    name = re.search(r"^theorem (\w+)", signature, re.MULTILINE)[1]
    targets[name] = signature

opening = "namespace GMIPivotChallenge\n\nopen GMIPivot\nopen scoped BigOperators\n\n"
closing = "\nend GMIPivotChallenge\n"
calls = {
    "cross_edge_certificate": "GMIPivot.cross_edge_certificate splits hs he hf hd p q s hp hq",
    "simultaneous_completion": "GMIPivot.simultaneous_completion splits hs hne pivots hm q hobs hunit",
    "elimination_by_saturation": "GMIPivot.elimination_by_saturation splits hs hne pivots hm hprime f",
}
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in targets.values()) + closing
solution = ("module\n\npublic import GMIPivot.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact " + calls[name] + "\n" for name, s in targets.items()) + closing)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = root / "palomar/GMIPivot" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(targets)} draft signatures in the Challenge and Solution.")
