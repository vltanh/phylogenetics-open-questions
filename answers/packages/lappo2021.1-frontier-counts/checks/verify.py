"""Check internal-side counts by explicit lineage merger reachability."""

from itertools import combinations
from math import comb, prod
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
from check import check, fronts, hooks, internals, leaves, pure, trees


def reachable_fronts(tree, side):
    pending = [side]
    seen = {side}
    events = [node for node in internals(tree) if leaves(node) <= side]
    while pending:
        current = pending.pop()
        for node in events:
            if set(node) <= current:
                successor = (current - set(node)) | {node}
                if successor not in seen:
                    pending.append(successor)
                    seen.add(successor)
    return seen


def caterpillar(labels):
    result = labels[0]
    for leaf in labels[1:]:
        result = (result, leaf)
    return result


def verify():
    for size in range(1, 6):
        taxa = frozenset(range(size))
        for gene in trees(taxa):
            for n in range(size + 1):
                for part in combinations(sorted(taxa), n):
                    side = frozenset(part)
                    assert len(reachable_fronts(gene, side)) == prod(fronts(x) for x in pure(gene, side))
    for m in range(2, 7):
        u, v = caterpillar(range(m)), caterpillar(range(m, 2 * m))
        x, y = 2 * m, 2 * m + 1
        gene = ((u, x), (v, y))
        side = leaves(u) | {y}
        assert check(gene, side) == m ** 2
        assert hooks(frozenset([*internals(u), *internals(v)])) == comb(2 * m - 2, m - 1)
    print("Internal-side frontiers and the crossed caterpillar family agree with the formulas.")


if __name__ == "__main__":
    subprocess.run([sys.executable, "-B", str(root / "check.py")], check=True)
    verify()
