"""Generate or check the matching draft Challenge and Solution source."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "GMIQuartet/Model.lean").read_text()
results = (ROOT / "GMIQuartet/Results.lean").read_text()
calls = {
    "CENTRALIZER": "cyclic_centralizer B v hV Z",
    "MAIN": "projected_saturation k hk",
    "FULL": "full_and_normalized k hk",
    "ELIMINATION": "finite_generators k hk",
    "EXAMPLE": "rank_minors_insufficient k hk",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = "namespace GMIQuartetChallenge\n\nopen GMIQuartet\nopen scoped BigOperators\n\n"
closing = "\nend GMIQuartetChallenge\n"
challenge = model + "\n" + opening + "\n".join(signature + "  sorry\n" for signature in statements.values()) + closing
solution = ("module\n\npublic import GMIQuartet.Results\n\npublic section\n\n" + opening +
            "\n".join(signature + "  exact GMIQuartet." + calls[label] + "\n"
                      for label, signature in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/GMIQuartet" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
