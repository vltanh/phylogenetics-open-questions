"""Synchronize the standalone Lean Challenge and Solution signatures."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "DisagreementLift/Model.lean").read_text()
results = (ROOT / "DisagreementLift/Results.lean").read_text()
calls = {
    "BLOCK": "local_block",
    "Q": "block_q_choice N hN i",
    "CUT": "cut_penalty T ht A hA hC",
    "LIFT": "block_replacement hr D hD hn S B J hb hj",
    "LARGE": "growing_disagreement n hn",
}
statements = {
    label: results.split(f"-- BEGIN {label} TARGET\n", 1)[1].split(f"-- END {label} TARGET\n", 1)[0]
    for label in calls
}
opening = "namespace DisagreementLiftChallenge\n\nopen DisagreementLift\nopen scoped BigOperators\n\n"
closing = "\nend DisagreementLiftChallenge\n"
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in statements.values()) + closing
solution = ("module\n\npublic import DisagreementLift.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact DisagreementLift." + calls[label] + "\n"
                      for label, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
args = parser.parse_args()
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/DisagreementLift" / (name + ".lean")
    if args.write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} Lean draft signatures in the Challenge and Solution.")
