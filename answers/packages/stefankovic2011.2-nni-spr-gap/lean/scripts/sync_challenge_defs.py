"""Match the standalone definitions in the Challenge against the Lean library."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "NNISPRGap"
TARGET = ROOT / "palomar/NNISPRGap/Challenge.lean"


def definitions():
    source = (LIB / "Model.lean").read_text()
    for module in ('Site', 'Fit', 'Sampling', 'Scale', 'Prune', 'Observations', 'Edits', 'Source', 'Failures', 'Weights', 'Construction', 'Samples', 'Table', 'Columns', 'BlockLaw', 'FiveCuts', 'Specification'):
        text = (LIB / (module + ".lean")).read_text()
        source += "\n" + text.split("@[expose] public noncomputable section\n\n", 1)[1]
    return source + "\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = TARGET.read_text()
    header = "open NNISPRGap\n"
    if text.count(header) != 1:
        raise SystemExit("Missing unique statement header")
    expected = definitions() + header + text.split(header)[1]
    if text != expected:
        if args.check:
            raise SystemExit("Definitions differ from the library")
        TARGET.write_text(expected)
    print("Independent challenge definitions match the library.")


if __name__ == "__main__":
    main()
