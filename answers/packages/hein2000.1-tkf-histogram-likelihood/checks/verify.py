"""Exact reference and cross-checks for the TKF91 histogram recursion."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path


@dataclass(frozen=True)
class Jet:
    value: Q
    du: Q = Q(0)
    dv: Q = Q(0)
    duu: Q = Q(0)
    duv: Q = Q(0)
    dvv: Q = Q(0)

    @staticmethod
    def constant(x):
        return x if isinstance(x, Jet) else Jet(Q(x))

    def __add__(self, other):
        other = self.constant(other)
        a, b = self, other
        return Jet(a.value + b.value, a.du + b.du, a.dv + b.dv,
                   a.duu + b.duu, a.duv + b.duv, a.dvv + b.dvv)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.value, -self.du, -self.dv, -self.duu, -self.duv, -self.dvv)

    def __sub__(self, other):
        return self + (-self.constant(other))

    def __rsub__(self, other):
        return self.constant(other) + (-self)

    def __mul__(self, other):
        a, b = self, self.constant(other)
        return Jet(
            a.value * b.value,
            a.du * b.value + a.value * b.du,
            a.dv * b.value + a.value * b.dv,
            a.duu * b.value + 2 * a.du * b.du + a.value * b.duu,
            a.duv * b.value + a.du * b.dv + a.dv * b.du + a.value * b.duv,
            a.dvv * b.value + 2 * a.dv * b.dv + a.value * b.dvv,
        )

    __rmul__ = __mul__

    def inverse(self):
        h = 1 / self.value
        return Jet(h, -h**2 * self.du, -h**2 * self.dv,
                   2 * h**3 * self.du**2 - h**2 * self.duu,
                   2 * h**3 * self.du * self.dv - h**2 * self.duv,
                   2 * h**3 * self.dv**2 - h**2 * self.dvv)

    def __truediv__(self, other):
        return self * self.constant(other).inverse()

    def __rtruediv__(self, other):
        return self.constant(other) * self.inverse()

    def __pow__(self, n):
        if n == 0:
            return Jet(Q(1))
        half = self ** (n // 2)
        square = half * half
        return square * self if n % 2 else square


def times_linear(poly, slope):
    result = [*poly, 0]
    for i, coefficient in enumerate(poly):
        result[i + 1] += slope * coefficient
    return result


def histogram_mass(source_length, counts, b, d, weight):
    """Normalized conditional likelihood for a constant substitution row."""
    letters = list(counts)
    degree = min(source_length, sum(counts.values()))
    a, beta = [1], []
    for letter in letters:
        slope = weight[letter] / b
        contribution = [counts[letter] * slope * coefficient for coefficient in a]
        beta = times_linear(beta, slope) if beta else [0] * len(a)
        beta = [old + new for old, new in zip(beta, contribution, strict=True)]
        a = times_linear(a, slope)

    coefficients = [1]
    for h in range(1, degree + 1):
        numerator = sum(beta[r] * coefficients[h - r - 1]
                        for r in range(min(len(beta), h)))
        correction = sum(a[r] * (h - r) * coefficients[h - r]
                         for r in range(1, min(len(a), h)))
        coefficients.append((Q(1, h)) * (numerator - correction))

    binomial_term = d ** source_length
    mass = binomial_term
    for k in range(1, degree + 1):
        binomial_term *= Q(source_length - k + 1, k) / d
        mass += binomial_term * coefficients[k]
    return (b ** sum(counts.values())) * mass


def grid_mass(source, target, b, d, weights):
    """Hein et al., Eq. (5), divided by the immortal and letter factors."""
    prev = [b**j for j in range(len(target) + 1)]
    for x in source:
        row = [d * prev[0]]
        for j, y in enumerate(target):
            row.append(d * prev[j + 1] + b * row[j]
                       + (weights[x, y] - b * d) * prev[j])
        prev = row
    return prev[-1]


def family_mass(source, target, b, d, weights):
    """Literal Eq. (1) summation of geometrically tailed mortal families."""
    prev = [b**j for j in range(len(target) + 1)]
    for x in source:
        row = []
        for j in range(len(target) + 1):
            offspring = sum(
                prev[start] * weights[x, target[start]] * b ** (j - 1 - start)
                for start in range(j)
            )
            row.append(d * prev[j] + offspring)
        prev = row
    return prev[-1]


def tkf_parameters(r, eta, equilibrium):
    """Physical TKF91 rates with insertion/deletion ratio 1/2 and F81."""
    d = (1 - r) / (1 - r / 2)
    b = d / 2
    survival = r**2
    p1 = survival * (1 - b)
    p1_dead = (1 - survival - d) * (1 - b)
    weights = {}
    for x, y in product(equilibrium, repeat=2):
        substitution = (eta if x == y else 0) + (1 - eta) * equilibrium[y]
        weights[x, y] = p1 * substitution / equilibrium[y] + p1_dead
    return b, d, weights


def stationary_factor(source, target, b, equilibrium):
    factor = Q(1, 2) ** (len(source) + 1) * (1 - b)
    for letter, count in Counter(source + target).items():
        factor *= equilibrium[letter] ** count
    return factor


def words(alphabet, longest):
    for length in range(longest + 1):
        for word in product(alphabet, repeat=length):
            yield "".join(word)


def run_checks():
    equilibrium = {"A": Q(1, 3), "B": Q(2, 3)}
    tested = {"grid_and_family": 0, "histogram_joint_values": 0,
              "exact_gradient_and_hessian": 0, "constant_row_inputs": 0}
    for r, eta in product((Q(1, 3), Q(1, 2), Q(4, 5)), (Q(1, 5), Q(3, 4))):
        b, d, weights = tkf_parameters(r, eta, equilibrium)
        j_b, j_d, j_w = tkf_parameters(Jet(r, du=Q(1)), Jet(eta, dv=Q(1)), equilibrium)
        for x, y in product(list(words("AB", 3)), repeat=2):
            grid = grid_mass(x, y, b, d, weights)
            assert grid == family_mass(x, y, b, d, weights)
            assert grid * stationary_factor(x, y, b, equilibrium) == (
                grid_mass(y, x, b, d, weights) * stationary_factor(y, x, b, equilibrium)
            )
            tested["grid_and_family"] += 1
            if len(set(x)) > 1:
                continue
            first = x[0] if x else "A"
            row = {letter: weights[first, letter] for letter in equilibrium}
            short = histogram_mass(len(x), Counter(y), b, d, row)
            assert short == grid
            assert short == histogram_mass(len(x), Counter(y[::-1]), b, d, row)
            tested["histogram_joint_values"] += 1
            jet_row = {letter: j_w[first, letter] for letter in equilibrium}
            factor = stationary_factor(x, y, j_b, equilibrium)
            fast_jet = factor * histogram_mass(len(x), Counter(y), j_b, j_d, jet_row)
            slow_jet = factor * grid_mass(x, y, j_b, j_d, j_w)
            assert fast_jet == slow_jet and fast_jet.value == short * stationary_factor(x, y, b, equilibrium)
            tested["exact_gradient_and_hessian"] += 1

        empty_mass = histogram_mass(4, {}, j_b, j_d, {})
        assert empty_mass == j_d**4 and empty_mass.du == 4 * d**3 * j_d.du
        assert empty_mass.duu == 12 * d**2 * j_d.du**2 + 4 * d**3 * j_d.duu
        assert empty_mass.dv == empty_mass.duv == empty_mass.dvv == 0

    # An arbitrary source also works when all used normalized substitution rows coincide.
    b, d, weights = tkf_parameters(Q(1, 2), Q(3, 4), {"A": Q(1, 4), "B": Q(1, 4), "C": Q(1, 2)})
    for x in words("AB", 5):
        for n in range(6):
            y = "C" * n
            assert histogram_mass(len(x), Counter(y), b, d, {"C": weights["A", "C"]}) == grid_mass(x, y, b, d, weights)
            tested["constant_row_inputs"] += 1

    # Both the scalar grid and compressed calculation encounter signed intermediate coefficients.
    b, d, weights = tkf_parameters(Q(1, 2), Q(9, 10), equilibrium)
    assert weights["A", "B"] - b * d < 0
    x = "A" * 40
    y = "ABBABBA" * 6
    counts = Counter(y)
    result = histogram_mass(len(x), counts, b, d, {c: weights["A", c] for c in counts})
    assert result == grid_mass(x, y, b, d, weights) > 0
    tested["larger_grid_cells"] = len(x) * len(y)
    tested["larger_nonconstant_coefficients"] = min(len(x), len(y))
    return tested


if __name__ == "__main__":
    results = run_checks()
    expected = json.loads(Path(__file__).with_name("results.json").read_text())
    assert results == expected
    print(json.dumps(results, indent=2))
