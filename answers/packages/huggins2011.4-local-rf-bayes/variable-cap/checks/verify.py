"""Cross-check against literal anchored split distances and exhaustive tree spaces."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solver import solve
from binary_consensus import solve_binary


def vertices(d):
    # Rooted relative to the external outgroup. Use integer bitsets for sides.
    common = set()
    prefix = 1
    pairs = []
    for j in range(d):
        bits = [1 << (1 + 3*j + k) for k in range(3)]
        group = sum(bits)
        common.add(group)
        prefix |= group
        if j+1 < d:
            common.add(prefix)
        pairs.append((bits[0] | bits[2], bits[0] | bits[1]))
    return {s: frozenset(common | {p[int(v > 0)] for p, v in zip(pairs, s)})
            for s in product((-1, 1), repeat=d)}


@lru_cache(None)
def binary_subtrees(leaves):
    """Every rooted binary hierarchy including its root when nonsingleton."""
    if leaves.bit_count() == 1:
        return [frozenset()]
    ans = []
    sub = (leaves-1) & leaves
    while sub:
        other = leaves ^ sub
        if sub & -leaves:
            for a, b in product(binary_subtrees(sub), binary_subtrees(other)):
                ans.append(a | b | {leaves})
        sub = (sub-1) & leaves
    return ans


def all_trees(n):
    ingroup = (1 << (n-1)) - 1
    binary = {s - {ingroup} for s in binary_subtrees(ingroup)}
    general = {frozenset(t) for b in binary for k in range(len(b)+1)
               for t in combinations(b, k)}
    return general, binary


def risk(t, trees, cap):
    return sum(min(len(t ^ a), cap) for a in trees)


def check():
    rng = random.Random(311)
    matrices = 0
    spaces = {}
    for d in (1, 2):
        corners = vertices(d)
        general, binary = all_trees(3*d+2)
        assert set(corners.values()) <= binary
        spaces[d] = (len(general), len(binary))
        for m in (1, 2, 3):
            for matrix in product(corners, repeat=m):
                obs = [corners[s] for row in matrix for s in (row, tuple(-v for v in row))]
                ans = solve([list(row) for row in matrix])
                opt = min(risk(t, obs, d) for t in general)
                assert opt == ans["total_loss"] == risk(corners[tuple(ans["signs"])], obs, d)
                matrices += 1
        for _ in range(8):
            obs = rng.choices(list(corners.values()), k=7)
            cap = rng.randint(1, 2*d+1)
            assert min(risk(t, obs, cap) for t in general) == min(
                risk(t, obs, cap) for t in corners.values())
    for d in range(3, 9):
        cube = vertices(d)
        for _ in range(12):
            m = rng.randint(1, 10)
            matrix = rng.choices(list(cube), k=m)
            obs = [cube[s] for row in matrix for s in (row, tuple(-v for v in row))]
            ans = solve([list(row) for row in matrix])
            assert min(risk(t, obs, d) for t in cube.values()) == ans["total_loss"]
            assert risk(cube[tuple(ans["signs"])], obs, d) == ans["total_loss"]
            matrices += 1
    # Separate, arbitrary profiles test the maximal observed split criterion.
    trees, binary = all_trees(6)
    for _ in range(150):
        obs = rng.choices(sorted(trees, key=sorted), k=rng.randint(1, 7))
        U = frozenset.union(*obs)
        intersections = {t & U for t in binary}
        maximal = {t for t in intersections if not any(t < other for other in intersections)}
        cap = rng.randrange(1, 7)
        literal = min(risk(t, obs, cap) for t in binary)
        predicted = min(sum(min(cap, 3 + len(a) - 2*len(t & a)) for a in obs) for t in maximal)
        assert literal == predicted
        result = solve_binary(6, obs, [1]*len(obs), cap)
        constructed = frozenset(result["nontrivial_splits"])
        assert constructed in binary and risk(constructed, obs, cap) == literal
        assert int(result["weighted_total_loss"]) == literal
    print(f"{matrices} paired matrices, 16 unpaired/cap cases, 150 general binary profiles")
    print("Full unrestricted and binary tree counts at 5 and 8 taxa:", spaces)


if __name__ == "__main__":
    check()
