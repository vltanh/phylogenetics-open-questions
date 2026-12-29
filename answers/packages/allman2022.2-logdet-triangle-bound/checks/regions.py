"""Exact region membership in the order ab, ac, bc for Figure 1 of the paper."""

import argparse
import json
from fractions import Fraction


def labels(x, y, z, simplex=False):
    if simplex:
        if min(x, y, z) <= 0 or x + y + z != 1:
            raise ValueError("Simplex distances must be positive and sum to one.")
        return {
            "tree": x < y == z,
            "triangle": y == z and x < 2 * y,
            "balanced": x < z and y < z,
            "skew": y < x and z < x < y + z,
        }
    if min(x, y, z) <= 0 or max(x, y, z) >= 1:
        raise ValueError("Determinant ratios must be strictly between zero and one.")
    return {
        "tree": z == y < x,
        "triangle": z == y and y**2 < x,
        "balanced": z < min(x, y) and x + y < 1 + z,
        "skew": x < min(y, z) and z * y < x,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "values",
        type=Fraction,
        nargs=3,
        metavar="VALUE",
        help="exact determinant ratio or normalized distance",
    )
    parser.add_argument(
        "--simplex",
        action="store_true",
        help="input normalized distances instead of determinant ratios",
    )
    args = parser.parse_args()
    try:
        print(json.dumps(labels(*args.values, simplex=args.simplex), indent=2))
    except ValueError as error:
        parser.error(str(error))
