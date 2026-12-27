"""Independent rational checks of calibration, scores and identifiability limits."""

from collections import Counter
from itertools import combinations, permutations, product
from math import ceil, comb, inf, prod
from random import Random

from gap_calibration import (Posterior, Q, bottleneck, conformal_cutoff, decode,
                             tolerance_cutoff)
from synthetic import fitted_pair_hmm, study


def possible(n, m, k):
    return (tuple(zip(i, j)) for i in combinations(range(n), k)
            for j in combinations(range(m), k))


def alignment_value(table, path, gamma):
    left, right = zip(*path) if path else ((), ())
    match = sum(q for i, row in enumerate(table.matches) for j, q in enumerate(row)
                if (i, j) in path) * 2
    gaps = sum(p for i, p in enumerate(table.left_gaps) if i not in left)
    gaps += sum(p for j, p in enumerate(table.right_gaps) if j not in right)
    return match + gamma * gaps


def mixed_posterior(n, m, paths, weights):
    total = sum(weights)
    return Posterior(tuple(tuple(sum((Q(w, total) for path, w in zip(paths, weights)
                                      if (i, j) in path), Q(0)) for j in range(m))
                           for i in range(n)), m)


def verify_tables():
    rng = Random(405)
    counts = 0
    for _ in range(120):
        n, m = rng.randrange(5), rng.randrange(5)
        paths = [path for k in range(min(n, m) + 1) for path in possible(n, m, k)]
        choices = rng.choices(paths, k=rng.randrange(1, 8))
        weights = [rng.randrange(1, 10) for _ in choices]
        table = mixed_posterior(n, m, choices, weights)
        thresholds = [bottleneck(table, k) for k in range(1, min(n, m) + 2)]
        edges = table.ratios()
        for k, limit in enumerate(thresholds, 1):
            literal = max((min(edges[i][j] for i, j in path) for path in possible(n, m, k)),
                          default=Q(0))
            assert limit == literal
        candidates = [Q(0), Q(1), Q(7, 2)] + [g for g in thresholds if g < inf]
        for gamma in candidates:
            best = decode(table, gamma)
            assert (alignment_value(table, best, gamma), -len(best)) == max(
                (alignment_value(table, path, gamma), -len(path)) for path in paths
            )
            assert bool(best) == (gamma < thresholds[0])
            for k, threshold in enumerate(thresholds, 1):
                assert len(best) < k or gamma < threshold
            counts += 1
    return counts


def verify_count_increase():
    diagonal = tuple((i, i) for i in range(4))
    posterior = mixed_posterior(4, 4, (diagonal, ((0, 2), (1, 3)), ((1, 1), (3, 2))),
                                (31, 14, 5))
    assert decode(posterior, Q(63, 16)) == ((1, 1),)
    assert decode(posterior, Q(65, 16)) == ((0, 2), (1, 3))
    assert bottleneck(posterior, 2) == Q(28, 5)


def explicit_hmm_paths(x, y):
    n, m = len(x), len(y)
    weights = []

    def visit(i, j, matches, weight):
        if i == n and j == m:
            weights.append((matches, weight / 10))
        else:
            if i < n:
                visit(i + 1, j, matches, weight / 10)
            if j < m:
                visit(i, j + 1, matches, weight / 10)
            if i < n and j < m:
                relative = 9 if x[i] == y[j] else 1
                visit(i + 1, j + 1, (*matches, (i, j)), weight * relative / 40)

    visit(0, 0, (), Q(1))
    return weights


def tail(n, k, p):
    return sum(comb(n, j) * p ** j * (1 - p) ** (n - j) for j in range(k, n + 1))


def actual_marginal_tail(scores, controls, rank):
    """Exact strict-tail probability over iid calibration and test draws."""
    mass = Counter(scores)
    seen, risk = Q(0), Q(0)
    for _, occurrence in sorted(mass.items()):
        probability = Q(occurrence, len(scores))
        risk += probability * tail(controls, rank, seen)
        seen += probability
    return risk


def verify_study():
    raw, controls, cutoff, tolerance, second = study()
    assert (cutoff, tolerance, second) == (Q(66177, 8390), Q(60993, 7174), Q(50625, 12694))
    models = []
    paths = 0
    for x, y in raw:
        model = fitted_pair_hmm(x, y)
        models.append(model)
        literal = explicit_hmm_paths(x, y)
        total = sum(w for _, w in literal)
        assert all(
            model.matches[i][j] == sum(w for chain, w in literal if (i, j) in chain) / total
            for i in range(4) for j in range(4)
        )
        paths += len(literal)
    assert sum(bool(decode(model, 1)) for model in models) == 246
    assert sum(bool(decode(model, cutoff)) for model in models) == 36
    assert sum(bool(decode(model, tolerance)) for model in models) == 20
    assert sum(len(decode(model, second)) >= 2 for model in models) == 32
    n = len(controls)
    rank = ceil((n + 1) * Q(9, 10))
    risks = [actual_marginal_tail([bottleneck(model, k) for model in models], n, rank)
             for k in (1, 2)]
    assert all(Q(7, 100) < p < Q(2, 25) for p in risks)
    return paths, risks


def verify_ranks():
    for values in product((0, 1, inf), repeat=4):
        orbit = set(permutations(values))
        false = sum(z[-1] > conformal_cutoff(z[:-1], Q(1, 3)) for z in orbit)
        assert Q(false, len(orbit)) <= Q(1, 3)
    law = (Q(1, 5), Q(3, 10), Q(1, 2))
    bad = Q(0)
    for cal in product(range(3), repeat=6):
        gamma = tolerance_cutoff(cal, Q(1, 2), Q(1, 5))
        risk = sum(p for i, p in enumerate(law) if i > gamma)
        if risk > Q(1, 2):
            bad += prod(law[i] for i in cal)
    assert bad <= Q(1, 5)
    assert conformal_cutoff([1, 2], Q(1, 5)) == inf
    assert tolerance_cutoff([1, 2], Q(1, 5), Q(1, 20)) == inf
    perfect = Posterior(((Q(1),),), 1)
    assert bottleneck(perfect) == inf
    assert decode(perfect, 1000) and not decode(perfect, inf)


def verify_identical_raw_law():
    # Each latent branch produces the same correlated pair law, whether
    # it emits both characters in a match or emits them in two states.
    def compare(theta):
        result = {}
        for a, b in product((0, 1), repeat=2):
            emitted = Q(9, 20) if a == b else Q(1, 20)
            together = theta * emitted
            split = (1 - theta) / 2 * (Q(9, 10) if a == b else Q(1, 10))
            result[a, b] = together + split
            assert together / (together + split) == theta
        return result

    assert compare(Q(1, 10)) == compare(Q(9, 10))
    model = Posterior(((Q(2, 3),),), 1)
    assert bottleneck(model) == 2
    assert decode(model, 1) and not decode(model, 2)
    for p in (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
        assert max(Q(4, 5) * p, Q(4, 5) * (1 - p)) >= Q(2, 5)


def main():
    counts = verify_tables()
    verify_count_increase()
    paths, risks = verify_study()
    verify_ranks()
    verify_identical_raw_law()
    print(f"{counts} AMAP settings matched exhaustive displays.")
    print(f"{paths} fitted pair-HMM paths checked against forward-backward marginals.")
    print("Exact rank risks (decimal display):", ", ".join(f"{float(p):.7f}" for p in risks))
    print("Nonmonotone count, null order statistics and identical-raw-law regret bound verified.")


if __name__ == "__main__":
    main()
