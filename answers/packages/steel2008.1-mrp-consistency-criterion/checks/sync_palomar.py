"""Synchronize the standalone Lean Challenge and Solution signatures."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "MRPPhase/Model.lean").read_text()
results = (ROOT / "MRPPhase/Results.lean").read_text()
calls = {
    "CRITERION": "consistency_criterion s truth hs",
    "NORMAL": "divergent_variance s truth rival hs hv",
    "REFINEMENT": "refinement_weight Y truth S q",
    "SMALL": "small_fixed_parameter truth beta hb hm",
    "THREE": "three_cherry_fixed truth ht beta hb",
    "PHASE": "caterpillar_fixed truth ht beta hb",
    "SCHEDULE": "caterpillar_schedule truth ht beta hb",
    "DECAY": "small_schedule truth beta hb hm",
    "THREEDECAY": "three_cherry_schedule truth ht beta hb",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = "namespace MRPPhaseChallenge\n\nopen MRPPhase Filter\nopen scoped BigOperators\n\n"
closing = "\nend MRPPhaseChallenge\n"
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in statements.values()) + closing
solution = ("module\n\npublic import MRPPhase.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact MRPPhase." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/MRPPhase" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
