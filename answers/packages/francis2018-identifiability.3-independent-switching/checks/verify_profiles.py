"""Independent checks of polynomial elimination, root counts and graph profiles."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product

from exceptions import add, certificate, eliminate, evaluate, interior_roots, mean_poly, remainder
from networks import assignment_data, networks, recover_named, unpack


def numeric_det(matrix):
    result = Q(1)
    for i, row in enumerate(matrix):
        if not row[i]:
            j = next((j for j in range(i+1, len(matrix)) if matrix[j][i]), None)
            if j is None:
                return Q(0)
            matrix[i], matrix[j] = matrix[j], row
            row = matrix[i]
            result *= -1
        result *= row[i]
        for other in matrix[i+1:]:
            c = other[i]/row[i]
            for j in range(i, len(row)):
                other[j] -= c * row[j]
    return result


def full_matrix(left, b, d, e, x):
    """Evaluate the original matrix without reducing its high rows."""
    n = b + max(e)
    matrix = [[Q(0)] * n for _ in range(n)]
    for i in range(b):
        matrix[i][i] = sum(x**a for a in left)/len(left)
        for k in e:
            matrix[i][i+k] -= Q(1, len(e))
    for i in range(b, n):
        matrix[i][i] = Q(1)
        matrix[i][i-b] = -sum(x**a for a in d)/len(d)
    return matrix


def check_certificate():
    # Uniform draws on the arrays give a match at 1/4.
    x, u = Q(1, 4), Q(1, 2)
    e, d = (4, 6, 6, 6, 6), (3, 5, 5, 5, 5)
    for left, first in [((5,), e), ((2,), (2,))]:
        F = {0: left*5, 1: d}
        G = {0: first if len(first) == 5 else first*5, 1: (4,)*5}
        r, p = certificate(F, G)
        t = x if r == 1 else u
        assert t**r == x and p and evaluate(p, t) == 0
        assert interior_roots(p) == (2 if r == 1 else 1)
        for i in F:
            assert evaluate(mean_poly(F[i]), x) == evaluate(mean_poly(G[i]), x)
    q = eliminate((5,), 4, d, e)
    assert evaluate(q, u) != 0
    B = full_matrix((5,), 4, d, e, x)
    assert all(sum(c*x**j for j, c in enumerate(row)) == 0 for row in B)
    for left in [(5,), (2, 4, 5)]:
        p = eliminate(left, 4, d, e)
        for t in [Q(0), Q(1, 7), x, u, Q(3, 4), Q(1), Q(2)]:
            assert evaluate(p, t) == numeric_det(full_matrix(left, 4, d, e, t))
    # Endpoints and a repeated interior root.
    assert interior_roots(tuple(map(Q, (0, -1, 5, -8, 4)))) == 1


@cache
def strict_order(left, right):
    p = add(mean_poly(left), mean_poly(right), -1)
    if not p:
        return 0
    if interior_roots(p):
        return None
    return 1 if evaluate(p, Q(1, 2)) > 0 else -1


@cache
def eliminate_pair(left, b, d, e):
    return eliminate(left, b, d, e)


def excluded(F, G):
    """Each pair gives a necessary determinant at a common x.

    A common root of the determinants must be a root of their gcd.
    This test can be inconclusive even for incompatible profiles.
    """
    j = next(i for i, lengths in enumerate(G) if len(set(lengths)) == 1)
    common = ()
    for i in range(len(F)):
        p = eliminate_pair(F[i], G[j][0], F[j], G[i])
        if not p:
            continue
        while p:
            common, p = p, remainder(common, p)
        if not interior_roots(common):
            return True
    return False


def screen_profiles(profiles):
    signs = [tuple(strict_order(d, e) for d, e in combinations(F, 2)) for F in profiles]
    for i, j in combinations(range(len(profiles)), 2):
        if any(a is not None and b is not None and a != b for a, b in zip(signs[i], signs[j], strict=True)):
            continue
        F, G = profiles[i], profiles[j]
        assert excluded(F, G) or excluded(G, F), (F, G)


def binary_rows(graph, z, order):
    """Prune branches of each resolved tree for binary emission probabilities."""
    par, _, leaves, root, depth = unpack(graph)
    patterns = list(product(range(2), repeat=len(leaves)))
    rows = {}
    for bits in product(range(2), repeat=len(order)):
        chosen = {v: next(iter(par[v])) for v in par if v != root}
        for v, b in zip(order, bits, strict=True):
            chosen[v] = sorted(par[v], key=lambda j: (depth[j], j), reverse=True)[b]
        row = {}
        for pattern in patterns:
            cond = {i: [Q(x == pattern[i]) for x in (0, 1)] for i in leaves}
            for v in sorted(depth, key=depth.get, reverse=True):
                if v == root:
                    continue
                above = cond.setdefault(chosen[v], [Q(1), Q(1)])
                for x in (0, 1):
                    above[x] *= ((1+z)*cond[v][x] + (1-z)*cond[v][1-x])/2
            row[pattern] = sum(cond[root])/2
        assert sum(row.values()) == 1
        rows[bits] = row
    return rows


def exact_root(value, exponent):
    def root(n):
        lo, hi = 0, n+1
        while lo+1 < hi:
            mid = (lo+hi)//2
            if mid**exponent > n:
                hi = mid
            else:
                lo = mid
        assert lo**exponent == n
        return lo
    return Q(root(value.numerator), root(value.denominator))


def test_channel(graph, z):
    order, _, distances = assignment_data(graph)
    rows = binary_rows(graph, z, order)
    pairs = next(iter(distances.values()))
    tests = {xy: {s: 4*int(s[xy[0]] == s[xy[1]] == 0) - 1 for s in rows[next(iter(rows))]}
             for xy in pairs}
    anchor = next(xy for xy in pairs if len({d[xy] for d in distances.values()}) == 1)
    for rates in product((Q(0), Q(1, 2), Q(2, 3), Q(1)), repeat=len(order)):
        # Propagate independent flip masks to generate the adjacent-site law.
        joint = {(s, t): Q(0) for s in tests[anchor] for t in tests[anchor]}
        for x, left in rows.items():
            for mask in rows:
                weight = Q(1, len(rows))
                for change, p in zip(mask, rates, strict=True):
                    weight *= p if change else 1-p
                y = tuple(i ^ j for i, j in zip(x, mask, strict=True))
                for s, a in left.items():
                    for t, b in rows[y].items():
                        joint[s, t] += weight * a * b
        assert sum(joint.values()) == 1
        means = {xy: sum(p*f[s] for (s, t), p in joint.items()) for xy, f in tests.items()}
        cross = {xy: sum(p*f[s]*f[t] for (s, t), p in joint.items()) for xy, f in tests.items()}
        fitted_z = exact_root(means[anchor], pairs[anchor])
        assert fitted_z == z
        assert tuple(recover_named(graph, fitted_z, means, cross).values()) == rates


def main():
    check_certificate()
    for m in (2, 3, 4):
        profiles, examples = [], {}
        for graph in networks(m):
            order, landmarks, distances = assignment_data(graph)
            examples.setdefault(len(order), graph)
            assert len(order) <= m-2
            lengths = tuple(tuple(sorted(d[i] for d in distances.values()))
                            for i in next(iter(distances.values())))
            assert any(len(set(d)) == 1 for d in lengths)
            for i, (pair, near) in enumerate(landmarks):
                for x, d in distances.items():
                    assert (d[pair] > near if x[i] else d[pair] == near)
                    for j in range(i+1, len(order)):
                        y = x[:j] + (1-x[j],) + x[j+1:]
                        assert distances[y][pair] == d[pair]
            profiles.append(lengths)
        assert set(examples) == set(range(m-1))
        screen_profiles(profiles)
        for graph in examples.values():
            test_channel(graph, Q(3, 5))
    print("PASS elimination, root counts, resolution profiles and observed adjacent-site inversion")


if __name__ == "__main__":
    main()
