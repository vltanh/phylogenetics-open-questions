"""Keep Palomar Challenge and Solution signatures synchronized."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "ProfileWeights/Model.lean").read_text()
results = (ROOT / "ProfileWeights/Results.lean").read_text()
calls = {
    "CRITERIA": "criterion_thresholds n d fixed free h",
    "COUNTS": "full_count_aicc n p d h hd",
    "PATH": "path_composition π s t hπ",
    "PAIR": "pair_law π w rateMass survival pair",
    "MISMATCH": "conditioned_pair_law π w rateMass survival hc hm",
    "INJECTIVE": "weight_identification π w w' c c' hw hw' hc hc' hM hEq",
    "FACTOR": "mismatch_pattern_factor p ρ sites",
    "EXACT": "conditional_test_size ρ score hρ level hl",
    "CONE": "fixed_nuisance_cone π w₀ hw₀ v",
    "GROUP": "merge_identical_profiles π group w",
    "PRIOR": "uniform_prior_power w",
    "WINDOW": "bic_window D signal d z b hSig hD hB",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(
        f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = ("namespace ProfileWeightsChallenge\n\nopen ProfileWeights Filter\n"
           "open scoped BigOperators Topology\n\nvariable {A I R P O : Type*}\n\n")
closing = "\nend ProfileWeightsChallenge\n"
challenge = model + "\n" + opening + "\n".join(
    statement + "  sorry\n" for statement in statements.values()) + closing
solution = ("module\n\npublic import ProfileWeights.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact ProfileWeights." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/ProfileWeights" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
