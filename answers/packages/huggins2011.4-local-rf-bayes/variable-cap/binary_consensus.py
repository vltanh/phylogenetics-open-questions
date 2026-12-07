"""Exact binary capped-RF consensus for common-taxon split profiles (Theorem 5).
The last taxon is the outgroup. Integer masks use the other n-1 taxa as bits.
"""
from fractions import Fraction
from itertools import combinations
import argparse
import json
from pathlib import Path


def compatible(a, b):
    return (a & b) in (0, a, b)


def refine(sides, n):
    full = (1 << (n-1)) - 1
    family = set(sides) | {full} | {1 << j for j in range(n-1)}
    answer = set(sides)
    for node in sorted(sides | {full}, key=int.bit_count):
        descendants = [x for x in family if x != node and (x & node) == x]
        children = sorted(x for x in descendants if not any(
            x != y and (x & y) == x for y in descendants))
        while len(children) > 2:
            joined = children.pop() | children.pop()
            children.append(joined)
            answer.add(joined)
    return answer


def solve_binary(n, trees, weights, cap):
    if type(n) is not int or n < 3 or len(trees) != len(weights) or not trees:
        raise ValueError("expected at least three taxa and a nonempty weighted profile")
    cap = Fraction(cap)
    weights = [Fraction(w) for w in weights]
    if cap <= 0 or min(weights) < 0 or sum(weights) == 0:
        raise ValueError("expected a positive cap and a positive total weight")
    full = (1 << (n-1))-1
    trees = [set(t) for t in trees]
    for t in trees:
        if any(type(x) is not int or not (0 < x < full) or x.bit_count() < 2 for x in t):
            raise ValueError("invalid nontrivial anchored split mask")
        if any(not compatible(a, b) for a, b in combinations(t, 2)):
            raise ValueError("incompatible input splits")
    universe = set.union(*trees)
    cover = set()
    for a, b in combinations(sorted(universe), 2):
        if a not in cover and b not in cover and not compatible(a, b):
            cover.update((a, b))
    best = None
    for size in range(len(cover)+1):
        for J in combinations(sorted(cover), size):
            if any(not compatible(a, b) for a, b in combinations(J, 2)):
                continue
            M = set(J) | {a for a in universe-cover if all(compatible(a, b) for b in J)}
            if any(all(compatible(a, b) for b in M) for a in cover-M):
                continue
            loss = sum(w * min(cap, n-3 + len(t) - 2*len(t & M))
                       for w, t in zip(weights, trees, strict=True))
            if best is None or loss < best:
                best = loss
                optimal_sides = M
    return {"nontrivial_splits": sorted(refine(optimal_sides, n)),
            "weighted_total_loss": str(best), "cover_size": len(cover)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path)
    args = parser.parse_args()
    data = json.loads(args.profile.read_text(), parse_float=Fraction)
    print(json.dumps(solve_binary(data["taxa"], data["trees"], data["weights"], data["cap"])))
