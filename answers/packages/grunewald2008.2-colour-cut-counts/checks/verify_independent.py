"""Use explicit decompositions to verify support counts on arbitrary allowed families."""

from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from quartet_counts import ranked_counts


def decomposition_counts(allowed, dimension):
    universe = (1 << dimension) - 1
    all_sets = range(1, universe + 1)
    pending = sorted(all_sets, key=int.bit_count)
    children = {}
    for parent in pending:
        if parent.bit_count() < 2 or not allowed[parent]:
            continue
        members = [1 << i for i in range(dimension) if parent & (1 << i)]
        choices = []
        for size in range(1, len(members)):
            for part in combinations(members, size):
                left = sum(part)
                right = parent - left
                if left < right:
                    choices.append((left, right))
        children[parent] = choices

    inside = [0] * (universe + 1)
    for parent in pending:
        if parent.bit_count() == 1:
            inside[parent] = 1
        else:
            inside[parent] = sum(inside[left] * inside[right]
                                 for left, right in children.get(parent, ()))

    outside = [0] * (universe + 1)
    outside[universe] = 1
    for parent in reversed(pending):
        for left, right in children.get(parent, ()):
            outside[left] += outside[parent] * inside[right]
            outside[right] += outside[parent] * inside[left]
    support = [inside[mask] * outside[mask] if mask.bit_count() >= 2 else 0
               for mask in range(universe + 1)]
    ordered = [inside[mask] * (1 << (mask.bit_count() - 1)) if mask else 0
               for mask in range(universe + 1)]
    return inside[universe], support, ordered


def main():
    random = Random(1650)
    for dimension in range(2, 10):
        size = 1 << dimension
        all_flags = [[0] * size, [1] * size]
        all_flags += [[random.randrange(2) for _ in range(size)] for _ in range(12)]
        for flags in all_flags:
            assert ranked_counts(flags, dimension) == decomposition_counts(flags, dimension)
    print("PASS: explicit inside and outside decomposition counts")


if __name__ == "__main__":
    main()
