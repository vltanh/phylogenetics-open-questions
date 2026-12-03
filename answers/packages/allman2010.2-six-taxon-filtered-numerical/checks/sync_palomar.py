"""Synchronize the independent Challenge and parallel Solution signatures."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
model = (ROOT / "FilteredNumerical/Model.lean").read_text()
results = (ROOT / "FilteredNumerical/Results.lean").read_text()
calls = {
    "PIVOT": "edge_tube_completion t p ht hp S hS hZ mask target i j hi hj",
    "JOINT": "three_state_joint t p p' ht hp hp' h",
    "PARAMETERS": "three_state_parameters t p p' ht hp hp' h",
    "SYMMETRIC": "three_state_symmetric t f g ht hf hg h",
    "FIBRE": "binary_star_fibre",
    "STAR": "binary_symmetric_star f g hf hg h",
}
statements = {
    marker: results.split(f"-- BEGIN {marker} TARGET\n", 1)[1].split(f"-- END {marker} TARGET\n", 1)[0]
    for marker in calls
}
opening = "namespace FilteredNumericalChallenge\n\nopen FilteredNumerical\n\n"
closing = "\nend FilteredNumericalChallenge\n"
challenge = model + "\n" + opening + "\n".join(s + "  sorry\n" for s in statements.values()) + closing
solution = ("module\n\npublic import FilteredNumerical.Results\n\npublic section\n\n" + opening +
            "\n".join(s + "  exact FilteredNumerical." + calls[marker] + "\n"
                      for marker, s in statements.items()) + closing)
parser = ArgumentParser(description=__doc__)
parser.add_argument("--write", action="store_true")
for name, contents in (("Challenge", challenge), ("Solution", solution)):
    path = ROOT / "palomar/FilteredNumerical" / (name + ".lean")
    if parser.parse_args().write:
        path.write_text(contents)
    elif path.read_text() != contents:
        raise SystemExit(f"stale generated source: {path}")
print(f"Matched {len(statements)} draft Lean Challenge and Solution signatures.")
