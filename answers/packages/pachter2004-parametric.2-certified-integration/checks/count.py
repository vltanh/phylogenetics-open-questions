"""Count admissible ranks and the exact MAP-region mass for a comparison system."""
import argparse
import json
from fractions import Fraction
from functools import lru_cache
from math import factorial


def count_ideals(n, edges):
    """Classical subset DP, independent of permutation enumeration and model scoring."""
    predecessors = [0] * n
    for i, j in edges:
        predecessors[j] |= 1 << i

    @lru_cache(None)
    def visit(mask):
        if mask == (1 << n) - 1:
            return 1
        return sum(visit(mask | (1 << i)) for i in range(n)
                   if not mask & (1 << i) and not predecessors[i] & ~mask)

    return visit(0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", type=int)
    parser.add_argument("--before", action="append", nargs=2, type=int, default=[],
                        metavar=("FIRST", "SECOND"), help="zero-based required order")
    args = parser.parse_args()
    if args.coordinates < 0:
        parser.error("coordinates must be nonnegative")
    if any(not 0 <= i < args.coordinates for pair in args.before for i in pair):
        parser.error("each comparison endpoint must be a coordinate index")
    relations = [(i, j) for i, j in args.before if i != j]
    count = count_ideals(args.coordinates, relations)
    print(json.dumps({"linear_extensions": count,
                      "map_mass": str(Fraction(count, factorial(args.coordinates)))}))
