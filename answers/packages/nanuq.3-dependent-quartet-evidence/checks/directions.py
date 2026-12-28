"""Simultaneous star and tree-ray confidence sets for NANUQ quartet counts."""

import argparse
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path

from evidence import Evidence

DIRECTIONS = tuple(permutations(range(3), 2))


def crosses(a, b, size, budget):
    """Check increasing prefixes of the fixed dyadic family with exact integers."""
    if a <= b:
        return False
    for level in range(1, size.bit_length() + 1):
        scale = 1 << level
        # The wealth is (1 + 1/scale)^a (1 - 1/scale)^b.
        lhs = budget.numerator * (scale + 1)**a * (scale - 1)**b
        rhs = budget.denominator * scale**(a + b + 1)
        if lhs >= rhs:
            return True
    return False


def retained(signs):
    """A direction (i, j) certifies a strictly larger frequency for i than j."""
    rays = [r for r in range(3) if all(i == r for i, _ in signs)]
    return {"star": not signs, "tree_rays": rays, "reject_tree": not rays,
            "strictly_greater": [list(pair) for pair in sorted(signs)]}


def infer(data, error=Fraction(1, 20)):
    """The error level, names, labels and test schedule are fixed before sampling."""
    if not 0 < error < 1:
        raise ValueError("error must lie strictly between zero and one")
    state = Evidence(data["quartets"])
    budget = Fraction(error) / (6 * len(state.counts))
    signs = {q: set() for q in state.counts}
    for locus in data["loci"]:
        state.observe(locus)
        for q in locus:
            counts = state.counts[q]
            for i, j in DIRECTIONS:
                if (i, j) not in signs[q] and crosses(counts[i], counts[j], sum(counts), budget):
                    signs[q].add((i, j))
    return {"loci": state.loci, "error": str(error),
            "quartets": {q: dict(retained(signs[q]), counts=ns) for q, ns in state.counts.items()}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--error", default="1/20", help="simultaneous directional error budget")
    args = parser.parse_args()
    print(json.dumps(infer(json.loads(args.input.read_text()), Fraction(args.error)),
                     sort_keys=True, indent=2))
