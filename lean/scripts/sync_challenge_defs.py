"""Check or synchronize the Mathlib-only definition block used by Comparator."""

from argparse import ArgumentParser
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "GroupElimination/Defs.lean"
TARGET = ROOT / "palomar/GroupElimination/Challenge.lean"


def block(text):
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"
    if text.count(begin) != 1 or text.count(end) != 1:
        raise ValueError("expected unique definition block")
    return text[text.index(begin):text.index(end, text.index(begin)) + len(end)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = TARGET.read_text()
    wanted = block(SOURCE.read_text())
    if block(text) != wanted:
        if args.check:
            raise SystemExit("Challenge definitions differ from GroupElimination.Defs")
        TARGET.write_text(text.replace(block(text), wanted))
    print("Challenge definitions match GroupElimination.Defs")


if __name__ == "__main__":
    main()
