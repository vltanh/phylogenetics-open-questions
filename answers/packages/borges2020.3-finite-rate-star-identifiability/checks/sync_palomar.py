"""Generate or check independent Challenge and matching Solution sources."""

from argparse import ArgumentParser
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1] / "lean"
model = (root / "FiniteRateStar/Model.lean").read_text()
results = (root / "FiniteRateStar/Results.lean").read_text()
targets = {}
for label in ("STAR", "EQUAL", "INPUT", "LOWER", "SHAPE"):
    target = results.split(f"-- BEGIN {label} TARGET\n", 1)[1]
    signature = target.split(f"-- END {label} TARGET\n", 1)[0]
    name = re.search(r"^theorem (\w+)", signature, re.MULTILINE)[1]
    targets[name] = signature

opening = "namespace FiniteRateStarChallenge\n\nopen FiniteRateStar\nopen scoped BigOperators\n\n"
closing = "\nend FiniteRateStarChallenge\n"
calls = {
    "arbitrary_star": "FiniteRateStar.arbitrary_star hn g g' hg hg' w w' hw hw' t t' ht ht' heq",
    "uniform_star": "FiniteRateStar.uniform_star hn g g' hg hg' w w' hw hw' d hd t' ht' heq",
    "equal_input_upper": "FiniteRateStar.equal_input_upper hn g g' hg hg' hei w w' hw hw' d hd t' ht' heq",
    "equal_input_lower": "FiniteRateStar.equal_input_lower K hK g hg hei",
    "gamma_first_bin_strict": "FiniteRateStar.gamma_first_bin_strict α β q q' u hα h hq hq' hu ha hb",
}
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in targets.values()) + closing
solution = ("module\n\npublic import FiniteRateStar.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact " + calls[name] + "\n" for name, s in targets.items()) + closing)

parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = root / "palomar/FiniteRateStar" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(targets)} draft signatures in the Challenge and Solution.")
