"""Synchronize the standalone Lean Challenge and Solution statements."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "MPPHRank/Model.lean").read_text()
results = (ROOT / "MPPHRank/Results.lean").read_text()
calls = {
    "AFFINE": "affine_rank H hH",
    "RANKS": "rank_identities G a b hP",
    "CYCLES": "dependencies_and_bridges G a b hP hD",
    "BOUNDS": "feasible_output_bounds g G a b hP hD hg he hC",
    "APPROX": "bridge_free_approximation g G a b H hP hD hH hB hg he hC",
    "SHARP": "sharp_cycle_family g q hg he hq",
    "COVER": "cover_cost_shift n E hE B",
    "DISTORTION": "cover_distortion v e τ N eps heps hcard hcover hbase hN",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(
        f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = ("namespace MPPHRankChallenge\n\nopen MPPHRank\n\n"
           "variable {I S K : Type*} [Fintype I] [Fintype S]\n\n")
closing = "\nend MPPHRankChallenge\n"
challenge = model + "\n" + opening + "\n".join(
    statement + "  sorry\n" for statement in statements.values()) + closing
solution = ("module\n\npublic import MPPHRank.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact MPPHRank." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/MPPHRank" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
