"""Synchronize the standalone Lean Challenge and Solution signatures."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "HaplotypeEncoding/Model.lean").read_text()
results = (ROOT / "HaplotypeEncoding/Results.lean").read_text()
calls = {
    "AFFINE": "affine_phase_space G anchor ha",
    "TAGS": "tag_criterion G hF",
    "OPTIMUM": "tagged_optimum G tag hF hI hC ht",
    "GAP": "strict_gap_example",
    "CLASSIFY": "classify_code k f encode hk hm hinj hfaith",
    "EDGE": "classify_edge_code f encode hinj hfaith hbound",
    "PRESERVE": "copied_code_preserves k f encode source hf hc hfaith G hbound",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(
        f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = "namespace HaplotypeEncodingChallenge\n\nopen HaplotypeEncoding\n\nvariable {n m q t : ℕ}\n\n"
closing = "\nend HaplotypeEncodingChallenge\n"
challenge = model + "\n" + opening + "\n".join(
    statement + "  sorry\n" for statement in statements.values()) + closing
solution = ("module\n\npublic import HaplotypeEncoding.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact HaplotypeEncoding." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/HaplotypeEncoding" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
