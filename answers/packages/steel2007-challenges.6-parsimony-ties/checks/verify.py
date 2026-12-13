"""Exact checks for the rank witness, the signed expectation, and the anchor bound."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def signed_perms():
    for perm in permutations(range(4)):
        inversions = sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
        yield perm, (-1) ** inversions


def entries(r, donor):
    # Vertices 5,6,7 are the cherry parent, cherry-side split endpoint,
    # and opposite split endpoint respectively. Edges use distinct legal rates.
    close, far = (3, 2) if donor else (2, 3)
    edges = [(5, 0), (5, 1), (5, 6), (6, close), (6, 7), (7, far), (7, 4)]
    rates = [Q(i, 20*r) for i in (1, 19, 2, 3, 11, 4, 5)]
    M = []
    for h, j in product(range(2), repeat=2):
        row = []
        for i, ell in product(range(2), repeat=2):
            total = Q(0)
            for ancestors in product(range(r), repeat=3):
                state = (h, 1-h, i, j, ell) + ancestors
                total += prod(1-(r-1)*p if state[u] == state[v] else p
                              for (u, v), p in zip(edges, rates))/r
            row.append(total)
        M.append(row)
    return M


def determinant(M):
    return sum(sign*prod(M[i][j] for i, j in enumerate(perm))
               for perm, sign in signed_perms())


def two_block_check(M):
    masses = [prod(M[i][j] for i, j in enumerate(perm)) for perm, _ in signed_perms()]
    signs = [s for _, s in signed_perms()]
    return sum(s*t*m*n for s, m in zip(signs, masses) for t, n in zip(signs, masses))


def five_leaf_edges():
    # Unique middle leaf and unordered pair of disjoint end-cherries.
    for mid in range(5):
        others = set(range(5)) - {mid}
        for pair in combinations(sorted(others), 2):
            other = sorted(others - set(pair))
            if pair[0] < other[0]:
                yield [(5, pair[0]), (5, pair[1]), (5, 6), (6, mid),
                       (6, 7), (7, other[0]), (7, other[1])]


def score(edges, x):
    return min(sum(z[u] != z[v] for u, v in edges)
               for a in product(range(2), repeat=3) for z in [x+a])


def verify_anchor():
    trees = list(five_leaf_edges())
    assert len(trees) == 15
    anchor = (1, 1, 0, 0, 0)
    special = [(h, 1-h, i, j, l) for h, i, j, l in product(range(2), repeat=4)]
    targets = [t for t in trees if score(t, anchor) == 1]
    assert len(targets) == 3
    for target in targets:
        for competitor in trees:
            margin = score(competitor, anchor) - score(target, anchor)
            worst = min(score(competitor, x) - score(target, x) for x in special)
            assert 8*margin + 8*worst >= 0
    return len(trees)*len(targets)*len(special)


if __name__ == '__main__':
    print(f'{verify_anchor()} five-leaf tree/target/special-column comparisons')
    for r in (2, 3, 4, 5):
        donor, recipient = entries(r, True), entries(r, False)
        d = determinant(recipient)
        assert determinant(donor) == two_block_check(donor) == 0
        assert d != 0 and two_block_check(recipient) == d*d
        print(f'r={r}, donor det=0, recipient det={d}, signed two-block check passed')
