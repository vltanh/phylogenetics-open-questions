"""Exact finite checks for the signed inverse, crossing sweep and certificates."""

from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
from decimal import Decimal, localcontext

from validate_order import (
    bounded_radius, global_checks, isolation, passing_orders, quartet_gap,
    split_weights, strongest_crossing, validate, validate_graph,
)


def distances(n, weights):
    result = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i, j in combinations(range(n), 2):
        value = sum(weight for (a, b), weight in weights.items() if (a < i <= b) != (a < j <= b))
        result[i][j] = result[j][i] = Fraction(value)
    return result


def crosses(left, right):
    a, b = left
    c, d = right
    return a < c < b < d or c < a < d < b


def brute_bottleneck(chords, weights):
    return max(min(weights[a], weights[b]) for a, b in combinations(chords, 2) if crosses(a, b))


def permute(matrix, permutation):
    return [[matrix[a][b] for b in permutation] for a in permutation]


def perturb(matrix, differences):
    result = [row.copy() for row in matrix]
    for (i, j), delta in zip(combinations(range(len(matrix)), 2), differences, strict=True):
        result[i][j] += delta
        result[j][i] += delta
    return result


def normal_equations(cols, y):
    """Exact least squares on a set of independent columns."""
    def dot(x, y):
        return sum(i * j for i, j in zip(x, y, strict=True))
    rows = [[Fraction(dot(x, z)) for z in cols] + [Fraction(dot(x, y))] for x in cols]
    for i in range(len(rows)):
        pivot = rows[i][i]
        assert pivot > 0
        row = rows[i] = [x / pivot for x in rows[i]]
        for j, r in enumerate(rows):
            if j != i:
                rows[j] = [x - r[i] * z for x, z in zip(r, row, strict=True)]
    return [r[-1] for r in rows]


def oracle(d):
    """Find a feasible least-squares face with nonnegative reduced costs."""
    pairs = tuple(combinations(range(len(d)), 2))
    y = [d[i][j] for i, j in pairs]
    cols = {(a, b): tuple(int((a < i <= b) != (a < j <= b)) for i, j in pairs) for a, b in pairs}
    for size in reversed(range(len(pairs) + 1)):
        for face in combinations(pairs, size):
            w = dict(zip(face, normal_equations([cols[p] for p in face], y), strict=True))
            if any(x <= 0 for x in w.values()):
                continue
            f = distances(len(d), w)
            residual = [f[i][j] - d[i][j] for i, j in pairs]
            if all(sum(x * r for x, r in zip(a, residual, strict=True)) >= 0 for a in cols.values()):
                return w
    raise AssertionError("no active face")

def intrinsic_checks(rng):
    for n in range(4, 8):
        pairs = tuple(combinations(range(n), 2))
        sides = [frozenset(i for i in range(1, n) if mask & (1 << (i-1)))
                 for mask in range(1, 1 << (n-1))]
        for _ in range(4):
            w = {p: Fraction(rng.randrange(10), 3) for p in pairs}
            d = distances(n, w)
            o = perturb(d, (rng.randrange(-1, 2) for _ in pairs))
            lookup = {frozenset(range(i+1, j+1)): x for (i, j), x in w.items()}
            order = rng.sample(range(n), n)
            permuted = permute(d, order)
            obs = {}
            for B in sides:
                score = isolation(d, B)
                assert score == lookup.get(B, 0)
                assert score == isolation(permuted, {order.index(x) for x in B})
                obs[B] = isolation(o, B)
                assert abs(obs[B] - score) <= 2
            labels = set(range(n))
            for b, c in combinations(sides, 2):
                parts = (b & c, b - c, labels - (b | c), c - b)
                if all(parts):
                    for q in product(*parts):
                        assert quartet_gap(o, q) >= 2 * min(obs[b], obs[c])

    # In the uniform incompatible mixture the mean is exactly a star.
    cuts = [{0, 1}, {0, 2}, {0, 3}]
    means = [[sum(Fraction(int((i in b) != (j in b)), 3) for b in cuts)
              for j in range(4)] for i in range(4)]
    assert all(means[i][j] == Fraction(2, 3) for i, j in combinations(range(4), 2))
    assert all(isolation(means, b) == 0 for b in cuts)
    assert not global_checks(means, 0).rejects_tree
    first = distances(4, {(0, 2): 1})
    second = distances(4, {(1, 3): 1})
    common = [[Fraction(2*x + y, 3) for x, y in zip(r, s)] for r, s in zip(first, second)]
    for side in cuts:
        assert isolation(common, side) == (2*isolation(first, side) + isolation(second, side))/3
    assert validate(common, Fraction(1, 27)).rejects_additivity


def projection_checks(rng):
    chords = tuple(combinations(range(4), 2))
    for _ in range(16):
        d = perturb(distances(4, {}), (rng.randrange(-3, 10) for _ in chords))
        o = perturb(d, (Fraction(rng.randrange(-2, 3), 2) for _ in chords))
        population, fit = oracle(d), oracle(o)
        y = validate_graph(o, 1, fit)
        assert y.dual_gap == 0
        assert validate_graph(o, 1, fit, y.dual) == y
        trial = {p: v + Fraction(1, 8) for p, v in fit.items()}
        for g in (y, validate_graph(o, 1, trial), validate_graph(o, 1, trial, y.dual)):
            for p in chords:
                ll, uu = g.interval(p)
                assert ll <= population.get(p, 0) <= uu
            trial_matrix, best = distances(4, g.weights), distances(4, fit)
            delta = sum((trial_matrix[i][j]-best[i][j])**2 for i, j in chords)
            assert delta <= g.dual_gap
            if not validate(d, 0).order_failures:
                assert not g.rejects_residual
    x = [4, 40, 0, 0, 20, 40]
    tree = [[0 if i == j else 2 + abs(a-b) for j, b in enumerate(x)] for i, a in enumerate(x)]
    w = {(0, 1): 16, (0, 5): 6, (1, 2): 1, (1, 3): 14, (1, 4): 2,
         (2, 3): 1, (3, 4): 5, (3, 5): 2, (4, 5): 15}
    verdict = validate_graph(tree, 0, w)
    assert not global_checks(tree, 0).rejects_tree
    assert verdict.signed.order_failures and not verdict.signed.rejects_additivity
    assert verdict.rejects_residual and verdict.dual_gap == 0 and verdict.squared_loss == 2328
    assert verdict.interval((1, 4)) == verdict.interval((3, 5)) == (2, 2)
    assert isolation(tree, {2, 3, 4}) == isolation(tree, {4, 5}) == 0
    assert global_checks(distances(6, w), 0).rejects_tree
    assert next(passing_orders(tree, 0), None) is not None


def diagnostics():
    # A unique largest quartet sum can coexist with all triangle inequalities.
    d = distances(4, {(0, 2): 3, (1, 3): 4})
    assert global_checks(d, 0).rejects_tree
    assert global_checks(d, 0).excess == 0
    assert not global_checks(d, Fraction(3, 2)).rejects_tree
    # All sums tie, yet one leaf has a negative limb.
    d = distances(4, {(0, 1): -1, (1, 2): 2, (2, 3): 2, (0, 3): 2})
    g = global_checks(d, 0)
    assert g.rejects_tree and g.gap == 0 and g.excess == 2
    assert not global_checks(d, Fraction(2, 3)).rejects_tree
    assert not list(passing_orders(d, 0))
    assert not validate(d, Fraction(1, 2)).order_failures

    # Unequal quartet sums from a noncircular five-taxon metric.
    parts = [0, 0, 1, 1, 1]
    d = [[0 if i == j else 2 if x == y else 1 for j, y in enumerate(parts)]
         for i, x in enumerate(parts)]
    assert global_checks(d, 0).excess == 0
    assert not list(passing_orders(d, 0))
    assert all(validate(permute(d, p), 0).order_failures for p in permutations(range(5)))
    assert next(passing_orders(d, 1), None) is not None

    for f, args in [
        (validate, (d, float("nan"))), (validate, (d, -1)), (validate, (d, float("inf"))),
        (validate, (d[:-1], 0)), (validate, ([[1]*5]*5, 0)), (isolation, (d, set())),
        (validate_graph, (d, 0, {(0, 1): -1})), (validate_graph, (d, 0, {(3, 3): 0})),
        (validate_graph, (d, 0, {}, {p: -1 for p in combinations(range(5), 2)})),
        (validate_graph, (d, 0, {}, {})), (bounded_radius, (5, 0, 1, 0.05)),
    ]:
        try:
            f(*args)
        except ValueError:
            continue
        raise AssertionError(f"{f} accepted invalid input")
    with localcontext() as ctx:
        ctx.prec = 90
        for n, m, a in [(4, 1, 20), (6, 10**6, 51), (50, 10**40, 10**30)]:
            upper = bounded_radius(n, m, 3, Fraction(1, a))
            r = 3 * (Decimal(n*(n-1)*a).ln() / (2*m)).sqrt()
            actual = Decimal(upper.numerator) / upper.denominator
            assert r <= actual <= r*(1 + Decimal("1e-26"))


def main():
    rng = Random(386107)
    for n in range(4, 12):
        chords = list(combinations(range(n), 2))
        for chord in chords:
            observed = split_weights(distances(n, {chord: 1}))
            assert observed == {entry: int(entry == chord) for entry in chords}

        for _ in range(70):
            weights = {entry: Fraction(rng.randrange(-10, 11), 5) for entry in chords}
            assert split_weights(distances(n, weights)) == weights
            a, b = strongest_crossing(n, weights)
            assert crosses(a, b)
            assert min(weights[a], weights[b]) == brute_bottleneck(chords, weights)

        for _ in range(30):
            weights = {chord: rng.randrange(0, 20) for chord in chords}
            population = distances(n, weights)
            epsilon = Fraction(1)
            perturbed = perturb(population, (rng.randrange(-1, 2) for _ in chords))
            validation = validate(perturbed, epsilon)
            assert not validation.order_failures
            for chord, estimate in validation.weights.items():
                assert abs(estimate - weights[chord]) <= validation.half_width
            a, b = validation.crossing
            assert quartet_gap(population, validation.quartet) >= 2 * min(weights[a], weights[b])
            if brute_bottleneck(chords, weights) > 8 * epsilon:
                assert validation.rejects_additivity

            tree = {
                (i, j): rng.randrange(1, 10)
                for i, j in chords if i == 0 or j == i + 1
            }
            permutation = rng.sample(range(n), n)
            population = permute(distances(n, tree), permutation)
            perturbed = perturb(population, (rng.randrange(-1, 2) for _ in chords))
            assert not validate(perturbed, epsilon).rejects_additivity

    exact_circular = distances(4, {(0, 2): 9, (1, 3): 10})
    exact_tree = distances(4, {(0, 2): 10})
    for perturbation in product((-1, 0, 1), repeat=6):
        assert validate(perturb(exact_circular, perturbation), 1).rejects_additivity
        for order in permutations(range(4)):
            assert not validate(perturb(permute(exact_tree, order), perturbation), 1).rejects_additivity
    wrongly_ordered = permute(exact_tree, (1, 0, 2, 3))
    verdict = validate(wrongly_ordered, 0)
    assert verdict.order_failures and not verdict.rejects_additivity
    positive_pendants = {(i, i + 1): 1 for i in range(4)}
    positive_pendants[0, 4] = 1
    native = distances(5, {**positive_pendants, (0, 2): 2, (0, 3): 3})
    verdict = validate(permute(native, (0, 1, 3, 4, 2)), 0)
    assert verdict.weights[0, 2] == 3 and verdict.weights[1, 3] == 2
    assert (0, 3) in verdict.order_failures and verdict.gap == 0
    intrinsic_checks(rng)
    projection_checks(rng)
    diagnostics()
    print("Signed basis, crossing oracle, thresholds, mixtures and exact NNLS certificates passed.")


if __name__ == "__main__":
    main()
