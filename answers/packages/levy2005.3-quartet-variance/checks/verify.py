"""Exact rational checks of quartet loss, covariance and the Gaussian example."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

from reduction import (
    covariance, first_weight, initial_members, pair, projected_loss,
    projected_product_norm, reduce_table, reduction_weight, update_members,
    variance_nj,
)


def quartet_vectors(table, taxa):
    return [
        (table[pair(a, b)]+table[pair(c, d)], table[pair(a, c)]+table[pair(b, d)],
         table[pair(a, d)]+table[pair(b, c)])
        for a, b, c, d in combinations(taxa, 4)
    ]


def quartet_loss(table, taxa):
    return sum((p-q)**2 for v in quartet_vectors(table, taxa) for p, q in combinations(v, 2))


def projected_norm(table, taxa):
    r = len(taxa)
    degree = dict.fromkeys(taxa, Q(0))
    for (a, b), value in table.items():
        degree[a] += value
        degree[b] += value
    return (sum(x*x for x in table.values())-sum(x*x for x in degree.values())/(r-2)
            + sum(degree.values())**2/(2*(r-1)*(r-2)))


def check_projection():
    rng = Random(91)
    count = 0
    for r in range(4, 12):
        taxa = list(range(r))
        for _ in range(20):
            z = [Q(rng.randrange(13), 12) for _ in taxa]
            t = {(a, b): z[a]*z[b] for a, b in combinations(taxa, 2)}
            dense = {edge: Q(rng.randrange(-10, 30), 7) for edge in t}
            assert projected_norm(t, taxa) == projected_product_norm(z)
            for table in (t, dense):
                assert quartet_loss(table, taxa) == (r-1)*(r-2)*projected_norm(table, taxa)
                count += 1
    return count


def check_first():
    rng = Random(33)
    count = 0
    for n in range(5, 11):
        for m in range(2, n-1):
            subsets = list(combinations(range(n), m))
            initial = initial_members(n, subsets)
            for _ in range(4):
                variances = [Q(rng.randrange(0, 20), 7) for _ in subsets]
                x, y = rng.sample(range(n), 2)
                optimum = first_weight(n, m, subsets, variances, x, y)
                assert optimum == reduction_weight(initial, variances, x, y)
                vx = sum(v for r, v in zip(subsets, variances) if x in r and y not in r)
                vy = sum(v for r, v in zip(subsets, variances) if y in r and x not in r)
                q, s = n-2, m-1
                a = Q((q-2)*s*(q-s), q*(q-1))
                diff = (projected_loss(initial, variances, x, y, Q(1, 2))
                        - projected_loss(initial, variances, x, y, optimum))
                assert diff == a*(vx+vy)*(optimum-Q(1, 2))**2
                assert (diff > 0) == (vx != vy and n != 2*m)
                count += 1
    return count


def check_repeated():
    rng = Random(633)
    checks = 0
    for n in range(6, 10):
        subsets = list(combinations(range(n), 3))
        members = initial_members(n, subsets)
        raw_tables = [
            {(i, j): Q(i in subset and j in subset) for i, j in combinations(range(n), 2)}
            for subset in subsets
        ]
        variances = [Q(rng.randrange(1, 5)) for _ in subsets]
        for join in range(n, 2*n-4):
            x, y = rng.sample(list(members), 2)
            weight = reduction_weight(members, variances, x, y)
            loss = projected_loss(members, variances, x, y, weight)
            raw_tables = [reduce_table(table, x, y, join, weight) for table in raw_tables]
            update_members(members, x, y, join, weight)
            assert loss == sum(v*projected_norm(t, list(members)) for v, t in zip(variances, raw_tables))
            for u, a in combinations(members, 2):
                for v, b in combinations(members, 2):
                    expected = sum(var*t[pair(u, a)]*t[pair(v, b)]
                                   for var, t in zip(variances, raw_tables))
                    assert covariance(members, variances, u, a, v, b) == expected
                    checks += 1
    return checks


def check_gaussian_covariance():
    subsets = list(combinations(range(5), 3))
    members = initial_members(5, subsets)
    variances = [4 if 0 in r and 1 not in r else 1 if 1 in r and 0 not in r else 0
                 for r in subsets]
    assert reduction_weight(members, variances, 0, 1) == Q(4, 5)
    for weight, expected in ((Q(4, 5), Q(4, 5)), (Q(1, 2), Q(5, 4))):
        cov = [[Q(0)]*3 for _ in range(3)]
        for subset, variance in zip(subsets, variances):
            t = {edge: Q(set(edge) <= set(subset)) for edge in combinations(range(5), 2)}
            reduced = reduce_table(t, 0, 1, 5, weight)
            sums, = quartet_vectors(reduced, [2, 3, 4, 5])
            contrast = [x-sum(sums)/3 for x in sums]
            for i in range(3):
                for j in range(3):
                    cov[i][j] += variance*contrast[i]*contrast[j]
        assert cov == [[expected*(int(i == j)-Q(1, 3)) for j in range(3)] for i in range(3)]


def weighted_tree(n, rng):
    edges = {(n, i): Q(rng.randrange(1, 9)) for i in range(3)}
    for i in range(3, n):
        u, v = rng.choice(list(edges))
        weight = edges.pop((u, v))
        join = n+i-2
        edges[u, join] = weight/2
        edges[join, v] = weight/2
        edges[join, i] = Q(rng.randrange(1, 9))
    return edges


def edge_sides(edges, n):
    adjacency = {}
    for u, v in edges:
        adjacency.setdefault(u, []).append(v)
        adjacency.setdefault(v, []).append(u)
    universe = frozenset(range(n))
    sides = {}
    for (u, v), value in edges.items():
        stack = [(u, v)]
        leaves = set()
        while stack:
            x, parent = stack.pop()
            if x < n:
                leaves.add(x)
            stack.extend((neighbor, x) for neighbor in adjacency[x] if neighbor != parent)
        part = frozenset(leaves)
        sides[frozenset((part, universe-part))] = value
    return sides


def check_clean_tree_and_shared_errors():
    rng = Random(110)
    count = 0
    for n in range(5, 10):
        for m in range(2, (n+1)//2+1):
            for _ in range(5):
                sides = edge_sides(weighted_tree(n, rng), n)
                subsets = list(combinations(range(n), m))
                estimates = {}
                shared = {}
                for subset in subsets:
                    selected = set(subset)
                    cuts = [w for split, w in sides.items() if all(selected & half for half in split)]
                    estimates[subset] = sum(cuts)
                    # Generate a separate signed edge perturbation on the same topology.
                signed = {split: Q(rng.randrange(-9, 10), 3) for split in sides}
                for subset in subsets:
                    shared[subset] = sum(v for split, v in signed.items()
                                         if all(set(subset) & half for half in split))
                variances = {r: Q(rng.randrange(8)) for r in subsets}
                inferred, _ = variance_nj(n, m, estimates, variances)
                assert inferred == {split for split in sides if all(len(half) > 1 for half in split)}
                cherry, = [half for split in sides for half in split if len(half) == 2][:1]
                x, y = sorted(cherry)
                table = {(a, b): sum(v for r, v in shared.items() if a in r and b in r)
                         for a, b in combinations(range(n), 2)}
                taxa = [i for i in range(n) if i not in (x, y)] + [n]
                tables = [reduce_table(table, x, y, n, Q(i)) for i in (0, 1)]
                difference = {edge: tables[0][edge]-tables[1][edge] for edge in tables[0]}
                assert quartet_loss(difference, taxa) == 0
                count += 1
    return count


if __name__ == "__main__":
    print(f"{check_projection()} projection and quartet-loss identities")
    print(f"{check_first()} closed first-weight cases, {check_repeated()} updated covariances")
    check_gaussian_covariance()
    print("2 exact Gaussian contrast covariances and " +
          f"{check_clean_tree_and_shared_errors()} clean-tree and shared-error checks")
