"""Calibrate resolved quartet rows for the optional NANUQ three-cycle screen."""

from argparse import ArgumentParser
import csv
from fractions import Fraction
import sys

from cycle_test import FixedSize, rational_text


def screen(counts, level=Fraction(1, 20), *, family=True, exact=True, budget=100, errors=0):
    """Use the whole prespecified table for the family threshold."""
    level = Fraction(level)
    if not counts or not 0 < level < 1:
        raise ValueError("supply a nonempty table and a level in (0,1)")
    alpha = level / len(counts) if family else level
    models, previous = {}, {}
    for row in counts:
        if len(row) != 3 or any(type(x) is not int or x < 0 for x in row) or not sum(row):
            raise ValueError("each row needs three resolved counts with positive total")
        y = tuple(sorted(row))
        if y not in previous:
            n = sum(y)
            if n not in models:
                models[n] = FixedSize(n)
            previous[y] = models[n].calibrate(y, budget=budget, alpha=alpha, exact=exact, errors=errors)
        result = previous[y]
        yield alpha, result.decision(alpha), result.lower, result.upper


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--level", type=Fraction, default=Fraction(1, 20))
    parser.add_argument("--per-row", action="store_true")
    parser.add_argument("--bounded", action="store_true")
    parser.add_argument("--errors", type=int, default=0)
    parser.add_argument("--budget", type=int, default=100)
    args = parser.parse_args()
    rows = [tuple(map(int, row)) for row in csv.reader(sys.stdin, delimiter="\t")]
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("level", "decision", "lower", "upper"))
    for a, decision, lo, hi in screen(rows, args.level, family=not args.per_row,
                                      exact=not args.bounded, budget=args.budget, errors=args.errors):
        writer.writerow((a, decision, rational_text(lo), rational_text(hi)))
