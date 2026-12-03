"""Generate or check independent Challenge and matching Solution sources."""

from argparse import ArgumentParser
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
model = (root / "BinaryStack/Model.lean").read_text()
results = (root / "BinaryStack/Results.lean").read_text()
targets = {}
for label in ("BRANCHING", "AUGMENTED", "BINARY"):
    target = results.split(f"-- BEGIN {label} TARGET\n", 1)[1]
    signature = target.split(f"-- END {label} TARGET\n", 1)[0]
    name = re.search(r"^theorem (\w+)", signature, re.MULTILINE)[1]
    targets[name] = signature

opening = "namespace BinaryStackChallenge\n\nopen BinaryStack\nopen scoped BigOperators\n\n"
closing = "\nend BinaryStackChallenge\n"
calls = {
    "branching_vectors": "BinaryStack.branching_vectors N hv ho u hu",
    "predicted_collapse_profile": "BinaryStack.predicted_collapse_profile N M C hn hN hM bN bM oN hP hC",
    "binary_stack_identification": "BinaryStack.binary_stack_identification N M hN hM bN bM oN hP rim",
}
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in targets.values()) + closing
solution = ("module\n\npublic import BinaryStack.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact " + calls[name] + "\n" for name, s in targets.items()) + closing)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = root / "palomar/BinaryStack" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(targets)} draft signatures in the Challenge and Solution.")
