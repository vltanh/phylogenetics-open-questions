"""Exact checks of the finite RM formulas on three labelled leaves."""

from fractions import Fraction as Q
from itertools import combinations, product


def probability_column(arcs, leaves, q, mu, column):
    out = Q(0)
    for labels in product(range(q), repeat=len(arcs) + 1):
        if tuple(labels[i] for i in leaves) == column:
            p = Q(1, q)
            for u, v in arcs:
                p *= (1 - (q - 1) * mu) if labels[u] == labels[v] else mu
            out += p
    return out


def leaf_distances(arcs, leaves):
    graph = [[] for _ in range(len(arcs) + 1)]
    for u, v in arcs:
        graph[u].append(v)
        graph[v].append(u)

    def distances(x, par, d, out):
        out[x] = d
        for y in graph[x]:
            if y != par:
                distances(y, x, d + 1, out)

    result = []
    for i, j in combinations(range(len(leaves)), 2):
        out = {}
        distances(leaves[i], -1, 0, out)
        result.append(out[leaves[j]])
    return result


def check_emissions():
    # The root has two tree children (1 and 2), both parents of reticulation 3.
    leaves = (4, 5, 6)
    common = ((0, 1), (0, 2), (1, 4), (2, 5), (3, 6))
    tree_pair = [common + ((u, 3),) for u in (1, 2)]
    metrics = [leaf_distances(T, leaves) for T in tree_pair]
    assert metrics[0] != metrics[1]
    assert [sum(d)//2 for d in metrics] == [6, 6]
    count = 0
    for q in (2, 3):
        mu = Q(1, 2 * q + 1)
        for tree, metric in zip(tree_pair, metrics):
            law = {c: probability_column(tree, leaves, q, mu, c)
                   for c in product(range(q), repeat=3)}
            assert sum(law.values()) == 1
            for (i, j), distance in zip(combinations(range(3), 2), metric):
                match = sum(p for c, p in law.items() if c[i] == c[j])
                assert (q * match - 1) / (q - 1) == (1 - q * mu)**distance
                count += 1
    return count


def check_transition():
    for r in range(5):
        for p in (Q(1, 5), Q(1, 2), Q(3, 4)):
            states = range(1 << r)
            def transition(a, b):
                h = (a ^ b).bit_count()
                return p**h * (1-p)**(r-h)
            for a in states:
                assert sum(transition(a, b) for b in states) == 1
                assert sum(transition(b, a) for b in states) == 1
            for mask in states:
                eigenvalue = (1 - 2*p)**mask.bit_count()
                for a in states:
                    value = sum(transition(a, b)*(-1)**(b & mask).bit_count() for b in states)
                    assert value == eigenvalue * (-1)**(a & mask).bit_count()


def main():
    count = check_emissions()
    check_transition()
    print(f"Verified {count} exact emission match probabilities and tensor transition eigenpairs.")


if __name__ == "__main__":
    main()
