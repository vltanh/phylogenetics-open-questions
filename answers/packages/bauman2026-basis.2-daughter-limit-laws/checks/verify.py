"""Exact Yule covariance and moment checks with Python's standard library."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb


def coordinate(i, j):
    return tuple(sorted((i, j)))


def daughter_toll(pair):
    return lambda i, j: int(coordinate(i, j) == pair)


def linear_transfer(tolls):
    """Solve the leaf-indexed two-daughter recurrence by a running sum."""
    weighted_sum = Q(0)
    values = [Q(0), Q(0)]
    for n in range(2, len(tolls)):
        values.append(tolls[n] + 2 * n * weighted_sum)
        weighted_sum += tolls[n] / (n * (n + 1))
    return values


def variances(g, k, max_n):
    """Center the two root tolls, then transfer their product."""
    splits = [range(1, n) for n in range(max_n + 1)]

    def means(toll):
        return linear_transfer(
            [Q(0), Q(0)]
            + [Q(sum(toll(i, n - i) for i in splits[n]), n - 1)
               for n in range(2, max_n + 1)]
        )

    mean_g, mean_k = means(g), means(k)
    b = [Q(0), Q(0)]
    for n in range(2, max_n + 1):
        products = []
        for i in splits[n]:
            j = n - i
            z_g = g(i, j) + mean_g[i] + mean_g[j] - mean_g[n]
            z_k = k(i, j) + mean_k[i] + mean_k[j] - mean_k[n]
            products.append(z_g * z_k)
        b.append(sum(products) / (n - 1))
    return mean_g, mean_k, b, linear_transfer(b)


def covariance_slope(a, b):
    r, s = sum(a), sum(b)
    threshold = r + s
    mean_a, mean_b, root_covariance, _ = variances(
        daughter_toll(a), daughter_toll(b), threshold
    )

    def defects(pair, means):
        size = sum(pair)
        root_probability = Q(2 - int(pair[0] == pair[1]), size - 1)
        return [means[i] - 2 * root_probability * i / (size * (size + 1))
                for i in range(1, size + 1)]

    tail = 2 * sum(x * y for x, y in zip(defects(a, mean_a), defects(b, mean_b)))
    return (
        sum(2 * root_covariance[n] / (n * (n + 1))
            for n in range(2, threshold + 1))
        + tail / (threshold * (threshold + 1))
    )


@cache
def shape_table(n):
    """List explicit ordered shapes, split counts and exact Yule weights."""
    if n == 1:
        return ((None, Counter(), Q(1)),)
    rows = []
    for i in range(1, n):
        for (left, lc, lp), (right, rc, rp) in product(
                shape_table(i), shape_table(n - i)):
            counts = lc + rc
            counts[coordinate(i, n - i)] += 1
            rows.append(((left, right), counts, lp * rp / (n - 1)))
    return tuple(rows)


def exhaustive_shapes():
    """Check all covariances, including coordinates that cannot coexist."""
    number_shapes, comparisons = 0, 0
    for n in range(1, 10):
        rows = shape_table(n)
        assert len(rows) == len({tree for tree, _, _ in rows})
        assert sum(weight for _, _, weight in rows) == 1
        number_shapes += len(rows)
        active = sorted({pair for _, counts, _ in rows for pair in counts})
        means = {
            a: sum(weight * counts[a] for _, counts, weight in rows)
            for a in active
        }
        for a, b in combinations_with_replacement(active, 2):
            expected = (
                sum(weight * counts[a] * counts[b] for _, counts, weight in rows)
                - means[a] * means[b]
            )
            ma, mb, _, covariance = variances(
                daughter_toll(a), daughter_toll(b), n
            )
            assert (ma[n], mb[n], covariance[n]) == (means[a], means[b], expected)
            comparisons += 1

    a, b = (1, 2), (1, 3)
    assert all(counts[a] == counts[b] for _, counts, _ in shape_table(4))
    assert sum(p * counts[a] for _, counts, p in shape_table(4)) == Q(2, 3)
    assert variances(daughter_toll(a), daughter_toll(b), 4)[-1][4] == Q(2, 9)
    return number_shapes, comparisons


def raw_mixed_moments(g, k, max_n):
    """Independent, uncentered conditional-product recurrence."""
    left_mean, right_mean, products = ([Q(0), Q(0)] for _ in range(3))
    for n in range(2, max_n + 1):
        xs, ys, raw_xy = Q(0), Q(0), Q(0)
        for i in range(1, n):
            j = n - i
            root_x, root_y = g(i, j), k(i, j)
            x_i, x_j = left_mean[i], left_mean[j]
            y_i, y_j = right_mean[i], right_mean[j]
            xs += root_x + x_i + x_j
            ys += root_y + y_i + y_j
            raw_xy += (root_x * root_y + root_x * (y_i + y_j)
                       + root_y * (x_i + x_j) + x_i * y_j + x_j * y_i
                       + products[i] + products[j])
        left_mean.append(xs / (n - 1))
        right_mean.append(ys / (n - 1))
        products.append(raw_xy / (n - 1))
    return [xy - x * y for x, y, xy in zip(left_mean, right_mean, products)]


def slope_checks():
    coordinates = [(i, r - i) for r in range(2, 9) for i in range(1, r // 2 + 1)]
    gram = [[Q(0) for _ in coordinates] for _ in coordinates]
    comparisons = 0
    for a_idx, a in enumerate(coordinates):
        for b_idx in range(a_idx, len(coordinates)):
            b = coordinates[b_idx]
            slope = covariance_slope(a, b)
            gram[a_idx][b_idx] = gram[b_idx][a_idx] = slope
            t = sum(a) + sum(b)
            mixed = raw_mixed_moments(daughter_toll(a), daughter_toll(b), t + 12)
            for n in range(t + 1, t + 13):
                assert mixed[n] == n * slope
                comparisons += 1
    # Rational symmetric elimination certifies positive definiteness.
    for col, row in enumerate(gram):
        pivot = row[col]
        assert pivot > 0
        for r in range(col + 1, len(gram)):
            factor = gram[r][col] / pivot
            for c in range(col, len(gram)):
                gram[r][c] -= factor * row[c]
    return comparisons, len(gram)


def multiply(f, g):
    out = [Q(0)] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i + j] += a * b
    return out


def integrate(polynomial):
    return sum(Q(coefficient, k + 1) for k, coefficient in enumerate(polynomial))


def profile_checks():
    h = [1, -6, 6]
    h_squared = multiply(h, h)
    assert integrate(h) == 0
    assert integrate(h_squared) == Q(1, 5)
    assert integrate(multiply(h_squared, h)) == Q(2, 35)
    split_sum = [(-1)**k * comb(4, k) + (k == 4) for k in range(5)]
    assert integrate(multiply(h, split_sum)) == Q(4, 35)
    variance = integrate(h_squared) / (1 - Q(2, 5))
    assert variance == Q(1, 3)
    assert (Q(2, 35) + 3 * variance * Q(4, 35)) / (1 - Q(2, 7)) == Q(6, 25)

    # Adding 1/n makes the mean of the profile exactly zero on every grid.
    for n in range(2, 25):
        discrete = [1 - 6 * Q(i * (n - i), n * n) + Q(1, n)
                    for i in range(1, n)]
        assert sum(discrete) == 0
        assert sum(h_i**2 for h_i in discrete) / (n - 1) == Q(
            (n + 1) * (n - 2) * (n - 3), 5 * n**3
        )


if __name__ == "__main__":
    shapes, comparisons = exhaustive_shapes()
    slopes, dimension = slope_checks()
    profile_checks()
    print(f"{shapes} exact shapes, {comparisons} finite covariance comparisons")
    print(f"{slopes} exact eventual slope checks and a positive {dimension}x{dimension} matrix")
    print("Critical profile and quadratic Colless moments checked exactly")
