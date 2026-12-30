"""Run the exact pairwise stage and the certified vector-profile hybrid on JSON."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

from hybrid import progressive
from pairwise import Row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--lambda", dest="lam", type=Fraction, default=Fraction(16))
    parser.add_argument("--width", type=int, default=8)
    args = parser.parse_args()
    source = json.loads(args.input.read_text())
    names = tuple(source["rows"])
    rows = [Row(source["rows"][name]["sequence"],
                {(i,j): Fraction(p) for i,j,p in source["rows"][name]["pairs"]})
            for name in names]
    alignment, merges = progressive(rows, lam=args.lam, width_limit=args.width,
                                    profile_options={"use_unpaired":False})
    aligned = [""] * len(names)
    for column in alignment.columns:
        members = dict(column)
        for i,row in enumerate(rows):
            aligned[i] += row.sequence[members[i]] if i in members else "-"
    print(json.dumps({
        "alignment": dict(zip(names,aligned)),
        "merges": [{"left":[names[i] for i in left],"right":[names[i] for i in right],
                    "arc_width":width,"lower":str(lo),"upper":str(hi)}
                   for left,right,width,lo,hi in merges],
    },indent=2))


if __name__ == "__main__":
    main()
