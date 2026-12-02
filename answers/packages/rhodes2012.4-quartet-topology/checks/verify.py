"""Exact checks for the binary derivative certificate and higher-state witness."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import json

from certify import PERMUTATIONS, certify, witness_center, witnesses

PRIME = 1009
DENOMINATOR = 101
NUMERATORS = (
    57, 23, 12, 78, 13, 64, 35, 79, 32, 67, 42, 94,
    61, 18, 72, 37, 89, 41, 63, 21, 81,
)
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def derivative_of_term(factors, params):
    """Differentiate the product of Bernoulli factors in the prime field."""
    vals = [params[col] if state else 1 - params[col] for col, state in factors]
    deriv = [0] * len(params)
    for k, (col, state) in enumerate(factors):
        d = 1 if state else -1
        for j, value in enumerate(vals):
            if j != k:
                d = d * value % PRIME
        deriv[col] += d
    return deriv


def derivative_matrix():
    """Rows are the first 15 lexicographic patterns, omitting 1111."""
    params = [n * pow(DENOMINATOR, -1, PRIME) % PRIME for n in NUMERATORS]
    rows = []
    for x in list(product((0, 1), repeat=4))[:-1]:
        row = [0] * len(params)
        for h, k in product((0, 1), repeat=2):
            pendant = [(4 + 2*i + (h if i < 2 else k), x[i]) for i in range(4)]
            factors = [(0, 1), (1, h), (2 + h, k)] + pendant
            row = [(p + q) % PRIME for p, q in
                   zip(row, derivative_of_term(factors, params), strict=True)]
        for h in (0, 1):
            pendant = [(13 + 2*i + h, x[i]) for i in range(4)]
            factors = [(0, 0), (12, h)] + pendant
            row = [(p + q) % PRIME for p, q in
                   zip(row, derivative_of_term(factors, params), strict=True)]
        rows.append(row)
    return rows


def pivot_columns(rows):
    work = [row[:] for row in rows]
    cols = []
    for j in range(len(work[0])):
        i = len(cols)
        found = next((k for k in range(i, len(work)) if work[k][j]), None)
        if found is None:
            continue
        cols.append(j)
        work[i], work[found] = work[found], work[i]
        for k in range(i + 1, len(work)):
            scale = work[k][j] * pow(work[i][j], -1, PRIME) % PRIME
            work[k] = [(a - b*scale) % PRIME for a, b in zip(work[k], work[i], strict=True)]
        if len(cols) == len(work):
            break
    return cols


def determinant_mod_square(rows):
    work = [row[:] for row in rows]
    determinant = 1
    for j in range(len(work)):
        found = next((k for k in range(j, len(work)) if work[k][j]), None)
        if found is None:
            return 0
        if found != j:
            work[j], work[found] = work[found], work[j]
            determinant = -determinant
        pivot = work[j][j]
        determinant = determinant * pivot % PRIME
        for k in range(j + 1, len(work)):
            scale = work[k][j] * pow(pivot, -1, PRIME) % PRIME
            work[k] = [(a - b*scale) % PRIME for a, b in zip(work[k], work[j], strict=True)]
    return determinant


def flattening(weights, states, split):
    left, right = split
    out = [[0] * states**2 for _ in range(states**2)]
    for pattern, mass in weights.items():
        row = states * pattern[left[0]] + pattern[left[1]]
        col = states * pattern[right[0]] + pattern[right[1]]
        out[row][col] = mass
    return out


def exact_rank(matrix):
    work = [[Fraction(x) for x in row] for row in matrix]
    r = 0
    for j in range(len(work[0])):
        found = next((k for k in range(r, len(work)) if work[k][j]), None)
        if found is None:
            continue
        work[r], work[found] = work[found], work[r]
        for k in range(r + 1, len(work)):
            if work[k][j]:
                scale = work[k][j] / work[r][j]
                work[k] = [a - b*scale for a, b in zip(work[k], work[r], strict=True)]
        r += 1
        if r == len(work):
            break
    return r


def verify():
    for row_start in [2, 4, 6, 8, 10, 13, 15, 17, 19]:
        assert 0 < NUMERATORS[row_start] < NUMERATORS[row_start + 1] < DENOMINATOR
    matrix = derivative_matrix()
    pivots = pivot_columns(matrix)
    assert len(pivots) == 15
    modular_determinant = determinant_mod_square([[row[j] for j in pivots] for row in matrix])
    assert modular_determinant
    example_ranks = {}
    for states in range(3, 10):
        a, b = witnesses(states)
        total = {pattern: a.get(pattern, 0) + b.get(pattern, 0)
                 for pattern in (a.keys() | b.keys())}
        normalizer = sum(total.values())
        assert normalizer == 8*states**2 + 2*states*(states-1) + 4
        shape = tuple(exact_rank(flattening(total, states, split)) for split in SPLITS)
        assert shape[:2] == (states**2, states**2)
        # Off-diagonal C-blocks all have a singular value. Two chosen pairs have rank 2.
        assert shape[2] == states + states*(states-1)//2 + 2
        assert min(shape) > 2 * states
        if states >= 4:
            for d in range(states + 1):
                for x in range(d + 1):
                    assert d + (states*(states-1) - x + 1)//2 > states
        else:
            survivors = [(d, x) for d in range(states + 1) for x in range(d + 1)
                         if d + (states*(states-1) - x + 1)//2 <= states]
            assert survivors == [(0, 0)]
        example_ranks[str(states)] = {"Z": normalizer, "A_B_C": shape}
    checked = 0
    for states in [3, 4]:
        center, radius = witness_center(states)
        reset = radius / 32
        transitions = [[(1-reset) * (i == j) + reset / states for j in range(states)]
                       for i in range(states)]
        smoothed = {}
        for x in product(range(states), repeat=4):
            subtotal = Fraction(0)
            for y, mass in center.items():
                term = mass
                for a, b in zip(y, x, strict=True):
                    term *= transitions[a][b]
                subtotal += term
            smoothed[x] = subtotal
        assert all(x > 0 for x in smoothed.values())
        for pair, perm in PERMUTATIONS.items():
            transformed = {tuple(x[i] for i in perm): p for x, p in smoothed.items()}
            assert certify(transformed, states, radius / 2) == pair
            assert certify(transformed, states, 2 * radius) is None
            checked += 1
    return {
        "perturbed_witness_certificates": checked,
        "prime": PRIME,
        "parameter_denominator": DENOMINATOR,
        "parameter_numerators": NUMERATORS,
        "zero_based_binary_jacobian_columns": pivots,
        "determinant_mod_prime": modular_determinant,
        "higher_state_population_ranks": example_ranks,
    }


if __name__ == "__main__":
    data = json.dumps(verify(), indent=2) + "\n"
    path = Path(__file__).with_name("results.json")
    if path.exists():
        assert path.read_text() == data
    else:
        path.write_text(data)
    print(data, end="")
