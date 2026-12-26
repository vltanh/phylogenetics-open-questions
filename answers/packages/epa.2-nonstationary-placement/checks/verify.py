"""Exact checks for the read placement examples, index and perturbation bound."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from placement import PAIRS, SPLITS, adjacency, build_index, edge, place, scaled_det


def refresh(t, pi):
    k = len(pi)
    return [[t * (a == b) + (1 - t) * pi[b] for b in range(k)] for a in range(k)]


def quartet_distribution(root, branch, pendant):
    """Rows indexed by q, a, b, c, with u the ancestor of q and a."""
    alphabet = range(len(root))
    law = {}
    for q, a, b, c in product(alphabet, repeat=4):
        law[q, a, b, c] = sum(
            root[u] * branch[u][v] * pendant[0][u][q] * pendant[1][u][a]
            * pendant[2][v][b] * pendant[3][v][c]
            for u, v in product(alphabet, repeat=2)
        )
    assert sum(law.values()) == 1
    return law


def tables_from_law(law, k):
    tables = {pair: [[F(0) for _ in range(k)] for _ in range(k)] for pair in PAIRS}
    for pattern, mass in law.items():
        for i, j in PAIRS:
            tables[i, j][pattern[i]][pattern[j]] += mass
    return tables


def check_convergence_example():
    uniform = [F(1, 4)] * 4
    branch = refresh(F(1, 2), [F(x, 16) for x in (7, 3, 3, 3)])
    pendant = [
        refresh(F(1, 2), [F(x, 32) for x in pi])
        for pi in ((12, 4, 8, 8), (8, 8, 8, 8), (9, 5, 9, 9), (11, 7, 7, 7))
    ]
    law = quartet_distribution(uniform, branch, pendant)
    tables = tables_from_law(law, 4)
    q_b = tables[0, 2]
    assert list(map(sum, q_b)) == [sum(col) for col in zip(*q_b, strict=True)]
    assert list(map(sum, q_b)) == [F(v, 32) for v in (10, 6, 8, 8)]
    assert [sum(col) for col in zip(*tables[0, 1], strict=True)] == uniform
    values = {p: scaled_det(table) for p, table in tables.items()}
    scores = [values[left] * values[right] for left, right in SPLITS]
    assert scores[0] > scores[1] == scores[2] == F(64, 3773) * scores[0]

    first = quartet_distribution([F(1), F(0), F(0), F(0)], branch, pendant)
    second = quartet_distribution([F(0), F(1, 3), F(1, 3), F(1, 3)], branch, pendant)
    assert all((first[p] / 4 + 3 * second[p] / 4) == law[p] for p in law)


def check_close_alternatives():
    uniform = [F(1, 2)] * 2
    pendant = refresh(F(1, 2), uniform)
    epsilon = F(1, 80)
    small = refresh(1 - epsilon, uniform)
    rest = refresh(1 / (2 * (1 - epsilon)), uniform)
    identity = [[F(1), F(0)], [F(0), F(1)]]
    first = quartet_distribution(uniform, small, (pendant, rest, pendant, pendant))
    second = {(q, b, a, c): x for (q, a, b, c), x in first.items() }
    star = quartet_distribution(uniform, identity, [pendant] * 4)

    def reference(probs):
        out = defaultdict(F)
        for (_, a, b, c), mass in probs.items():
            out[a, b, c] += mass
        return out

    assert reference(first) == reference(second) == reference(star)
    assert 0 < sum(abs(first[p] - second[p]) for p in first) / 2 <= 2 * epsilon
    assert sum(abs(first[p] - star[p]) for p in first) / 2 <= epsilon


def add_leaf(edges, target, leaf, internal):
    u, v = target
    return (edges - {target}) | {edge(u, internal), edge(v, internal), edge(leaf, internal)}


def check_hierarchy():
    trees = [{(-1, 0), (-1, 1), (-1, 2)}]
    placements = 0
    for n in range(3, 8):
        following = []
        for edges in trees:
            index = build_index(edges)
            assert set(index.edges()) == edges
            for true_edge in edges:
                extended = add_leaf(edges, true_edge, n, 1 - n)
                new = adjacency(extended)

                def distance(a, b):
                    stack = [(a, None, 0)]
                    while stack:
                        v, parent, length = stack.pop()
                        if v == b:
                            return length
                        stack.extend((u, v, length + 1) for u in new[v] if u != parent)
                    raise AssertionError("disconnected test graph")

                current = index
                depth = 0
                while current.single is None:
                    rows = (n,) + current.panel
                    costs = [
                        distance(rows[i], rows[j]) + distance(rows[k], rows[l])
                        for ((i, j), (k, l)) in SPLITS
                    ]
                    assert sorted(costs)[0] < sorted(costs)[1] == sorted(costs)[2]
                    child = current.children[costs.index(min(costs))]
                    assert child is not None and child.size <= (current.size + 1) // 2
                    current = child
                    depth += 1
                assert current.single == true_edge
                assert depth <= (index.size - 1).bit_length()
                placements += 1
                if n < 7:
                    following.append(extended)
        trees = following
    return placements


def check_perturbations_and_calls():
    rng = random.Random(1801)
    for k in (2, 3, 4, 8):
        for _ in range(20):
            weights = [[rng.randint(0, 8) for _ in range(k)] for _ in range(k)]
            mass = sum(map(sum, weights))
            original = [[F(x, mass) for x in row] for row in weights]
            altered = [row[:] for row in original]
            a, b, c, d = (rng.randrange(k) for _ in range(4))
            delta = altered[a][b] / 2
            altered[a][b] -= delta
            altered[c][d] += delta
            error = sum(abs(x - y) for left, right in zip(original, altered) for x, y in zip(left, right))
            o, m = map(scaled_det, (original, altered))
            assert 0 <= o <= 1 and 0 <= m <= 1
            assert abs(o - m) <= F(k**k, (k-1)**(k-1)) * error

    index = build_index([(-1, 0), (-1, 1), (-1, 2)])
    read = [0, 0, 1, 1]
    other = [0, 1, 0, 1]
    assert place(index, read, {0: read, 1: other, 2: other}, 2).size == 3
    assert place(index, read, {0: read, 1: other, 2: other}, 2, greedy=True).single == (-1, 0)
    read *= 2048
    other *= 2048
    assert place(index, read, {0: read, 1: other, 2: other}, 2).single == (-1, 0)
    assert place(index, read, {0: read, 1: other, 2: other}, 2, corruptions=len(read)).size == 3


if __name__ == "__main__":
    check_convergence_example()
    check_close_alternatives()
    print("Exact four-state convergence, heterogeneous root laws and close-placement TV examples passed.")
    count = check_hierarchy()
    check_perturbations_and_calls()
    print(f"Verified all {count} attachment paths through seven reference leaves, determinant bounds, edge calls and abstentions.")
