"""Compare the accelerated sums with enumerated fragment paths."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import prod

from mixture import Edge, capped_evidence, history_characters, matchings, stationary_lengths

R = F(1, 2)
MIX = ((F(2, 5), F(0)), (F(3, 5), F(2, 3)))


def edge_at(x, mixture=MIX):
    alpha = x*x
    beta = R*(1-x)/(1-R*x)
    gamma = 1 - (beta/R)/(1-alpha)
    return Edge(R, mixture, alpha, beta, gamma)


def gap_orders(d, i):
    for positions in combinations(range(d+i), d):
        deletes = set(positions)
        yield tuple(1 if j in deletes else 2 for j in range(d+i))


def brute_joint(edge, n, m, pairs):
    x = y = 0
    gaps = []
    for i, j in (*pairs, (n, m)):
        gaps.append(tuple(gap_orders(i - x, j - y)))
        x, y = i + 1, j + 1

    def fragment_length(k):
        return sum(w * (1-rho) * rho**(k-1) for w, rho in edge.mixture)

    def score(order):
        @lru_cache(None)
        def walk(at, previous):
            if at == len(order):
                return edge.transitions[previous][3]
            kind = order[at]
            return edge.transitions[previous][kind] * sum(
                fragment_length(end-at) * walk(end, kind)
                for end in range(at+1, len(order)+1)
                if all(step == kind for step in order[at:end])
            )
        return walk(0, 3)

    return sum(score(tuple(step for g, gap in enumerate(shuffle)
                           for step in ((0,) if g else ()) + gap))
               for shuffle in product(*gaps))


def check_pair():
    tests = 0
    for model in (edge_at(F(1, 2)), edge_at(F(2, 3)),
                  edge_at(F(3, 4), ((F(1), F(0)),))):
        q = stationary_lengths(R, model.mixture, 8)
        length_total = {}
        for n, m in product(range(5), repeat=2):
            mass = F(0)
            for matching in matchings(n, m):
                answer = model.joint(n, m, matching)
                assert answer == brute_joint(model, n, m, matching)
                transposed = tuple((y, x) for x, y in matching)
                assert answer == model.joint(m, n, transposed)
                mass += answer
                tests += 1
            length_total[n, m] = mass
        for n in range(5):
            lower = sum(length_total[n, m] for m in range(5))
            assert lower <= q[n] <= lower+1-sum(q[:5])
        if len(model.mixture) == 1:
            assert q == [(1-R)*R**n for n in range(9)]
        g = [sum(w*(1-rho)*rho**j for w, rho in model.mixture)
             for j in range(len(q)-1)]
        for n in range(1, len(q)):
            assert q[n] == R*sum(g[k-1]*q[n-k] for k in range(1, n+1))
    return tests


def covarion():
    """A rational reversible branch kernel on (observed sign, hidden class)."""
    matrix = [[F(0)] * 4 for _ in range(4)]
    for i, row in enumerate(matrix):
        row[i ^ 1] = F(1, 8)
        row[i ^ 2] = F(1, 20) if i % 2 == 0 else F(1, 4)
        row[i] = 1 - sum(row)
    return matrix


def check_tree():
    z = edge_at(F(1, 2))
    a = [(3, 0, z), (3, 1, z), (3, 2, z)]
    b = [(0, 3, z), (3, 1, z), (3, 2, z)]
    matrix = covarion()
    words = [(0,), (0,), (1,)]
    lengths = {v: len(word) for v, word in enumerate(words)}
    data = {(v, j): (2*letter, 2*letter+1)
            for v, word in enumerate(words) for j, letter in enumerate(word)}
    root_prior = (F(1, 4),)*4

    def bracket(root, tree, cap):
        kernels = {(u, v): matrix for u, v, _ in tree}
        return capped_evidence(root, tree, lengths, data, root_prior,
                               kernels, R, MIX, cap)

    complete = [(u, v, model, ((0, 0),)) for u, v, model in a]
    exact_component = sum(root_prior[h] * prod(matrix[h][x] for x in leaves)
                          for h in range(4)
                          for leaves in product(*(data[v, 0] for v in range(3))))
    direct = history_characters(3, {**lengths, 3: 1}, complete, data,
                                root_prior, {(u, v): matrix for u, v, _ in a})
    assert direct == exact_component

    previous = F(0)
    final = None
    for cap in range(6):
        final = bracket(3, a, cap)
        assert final == bracket(0, b, cap)
        lower, upper = final
        assert 0 < lower and previous <= lower <= upper <= 1
        previous = lower
    return tuple(map(float, final))


if __name__ == '__main__':
    pair_cases = check_pair()
    small_tree = check_tree()
    print(f"{pair_cases} direct pair comparisons, transposition and marginal checks")
    print(f"Six capped covarion tree calculations checked after rerooting: {small_tree}")
