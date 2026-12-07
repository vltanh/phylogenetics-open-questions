#!/usr/bin/env python3
"""Independent enumeration of complete assignments and small ideal checks."""

from collections import Counter
from itertools import combinations_with_replacement, product

import sympy as sp

from invariants import complete_generators, degree_basis, pattern_polynomials


def enumerate_images(parents, observed):
    result = {}
    for assignment in product(range(2), repeat=len(parents) + 1):
        pattern = tuple(assignment[i] for i in observed)
        counts = [0] * 4
        for child, parent in enumerate(parents, 1):
            counts[2 * assignment[parent] + assignment[child]] += 1
        if pattern not in result:
            result[pattern] = Counter()
        result[pattern][tuple(counts)] += 1
    return result


def check_pruning():
    examples = [
        (), (0,), (0, 0), (0, 1), (0, 0, 2),
        (0, 0, 0, 0), (0, 0, 1, 1, 2, 2), (0, 1, 1, 2, 3, 3)
    ]
    cases = 0
    for parents in examples:
        for mask in product(range(2), repeat=len(parents) + 1):
            obs = tuple(i for i, used in enumerate(mask) if used)
            assert pattern_polynomials(parents, obs) == enumerate_images(parents, obs)
            cases += 1
    print(f'{cases} exact comparisons with exhaustive vertex labelings')


def check_zero_edge():
    for observed, constant in (((), 2), ((0,), 1)):
        images = pattern_polynomials((), observed)
        names = sp.symbols(f'p:{len(images)}')
        actual = complete_generators(list(images.values()), names)
        expected = [name - constant for name in names]
        assert sp.groebner(actual, *names, domain=sp.QQ) == sp.groebner(
            expected, *names, domain=sp.QQ
        )


def check_cherry():
    images = pattern_polynomials((0, 0), (1, 2))
    names = sp.symbols('p00 p01 p10 p11')
    assert degree_basis(list(images.values()), names, 1) == [names[2] - names[1]]
    assert complete_generators(list(images.values()), names) == [names[2] - names[1]]
    assert len(degree_basis(list(images.values()), names, 2)) == 4
    print('hidden-root cherry: one linear generator and no additional generator')


def check_star():
    images = pattern_polynomials((0, 0, 0, 0), (1, 2, 3, 4))
    columns = [images[k * (0,) + (4 - k) * (1,)] for k in reversed(range(5))]
    names = sp.symbols('z0:5')
    expected = sp.Matrix(3, 3, lambda a, b: names[a + b]).det()
    gen = complete_generators(columns, names)
    assert len(gen) == 1 and sp.expand(gen[0] - expected) == 0
    print('four-leaf star after identifying equal-count patterns: one Hankel cubic')


def check_balanced_quartet():
    parents = (0, 0, 1, 1, 2, 2)
    observed = (3, 4, 5, 6)
    params = sp.symbols('a00 a01 a10 a11')
    expected = []
    for polynomial in enumerate_images(parents, observed).values():
        expected.append(sum(c * sp.prod(a ** k for a, k in zip(params, exps))
                            for exps, c in polynomial.items()))
    names = sp.symbols('p:16')
    images = list(pattern_polynomials(parents, observed).values())
    substitutions = dict(zip(names, expected))
    degree_two = degree_basis(images, names, 2)
    assert len(degree_two) == 115
    assert all(sp.expand(q.xreplace(substitutions)) == 0 for q in degree_two)
    # Evaluate the candidate columns at deterministic points until a rank witness appears.
    pairs = list(combinations_with_replacement(range(len(names)), 2))
    from random import Random
    random = Random(27)
    rows = []
    for _ in range(30):
        point = dict(zip(params, (random.randrange(101) for _ in params)))
        values = [int(q.xreplace(point)) % 101 for q in expected]
        rows.append([values[i] * values[j] % 101 for i, j in pairs])
    rank_free = 0
    for j in range(len(pairs)):
        pivot = next((i for i in range(rank_free, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[rank_free], rows[pivot] = rows[pivot], rows[rank_free]
        factor = pow(rows[rank_free][j], -1, 101)
        row = [x * factor % 101 for x in rows[rank_free]]
        for i in range(rank_free + 1, len(rows)):
            scale = rows[i][j]
            rows[i] = [(x - scale * y) % 101 for x, y in zip(rows[i], row)]
        rank_free += 1
    assert rank_free == len(pairs) - 115
    print('balanced binary quartet: 115 independent quadrics, exact rank witness modulo 101')


if __name__ == '__main__':
    check_pruning()
    check_zero_edge()
    check_cherry()
    check_star()
    check_balanced_quartet()
