#!/usr/bin/env python3
"""Exact checks for visible redraws, TKF91 profile updates and hidden-class design."""

from fractions import Fraction as F
from itertools import product
from functools import cache

A = (0, 1)
UNIT = {(0, 0): F(1)}
ZERO = {}


def add(*terms):
    result = {}
    for term in terms:
        for exponent, weight in term.items():
            result[exponent] = result.get(exponent, F(0)) + weight
    return {exponent: weight for exponent, weight in result.items() if weight}


def scale(weight, term):
    return {exponent: weight * value for exponent, value in term.items() if weight * value}


def mul(first, second):
    result = {}
    for x, p in first.items():
        for y, q in second.items():
            k = tuple(a + b for a, b in zip(x, y))
            result[k] = result.get(k, F(0)) + p * q
    return result


def mark(a):
    return {tuple(int(b == a) for b in A): F(1)}


def evaluate(term, p, index=None):
    return sum(
        mass * p[0] ** exponent[0] * p[1] ** exponent[1]
        * (1 if index is None else exponent[index])
        for exponent, mass in term.items()
    )


def prune(observations, retention):
    """Root -> interior -> first two leaves, plus third leaf directly at root."""
    edges = ((0, 1), (1, 2), (1, 3), (0, 4))

    def child(index):
        vertex = edges[index][1]
        unseen, seen = node(vertex)
        pr = retention[index]
        return add(unseen, scale(1 - pr, add(*(mul(mark(a), seen[a]) for a in A)))), tuple(
            scale(pr, v) for v in seen
        )

    def node(vertex):
        if vertex >= 2:
            obs = observations[vertex - 2]
            if obs is None:
                return UNIT, (ZERO, ZERO)
            return ZERO, tuple(UNIT if a == obs else ZERO for a in A)
        first, second = (0, 3) if vertex == 0 else (1, 2)
        u, v = child(first)
        s, t = child(second)
        return mul(u, s), tuple(add(mul(u, t[a]), mul(v[a], s), mul(v[a], t[a])) for a in A)

    unseen, seen = node(0)
    return add(unseen, *(mul(mark(a), seen[a]) for a in A))


def literal(observations, retention):
    edges = ((0, 1), (1, 2), (1, 3), (0, 4))
    result = ZERO
    for copies in product((False, True), repeat=4):
        origin = list(range(5))
        weight = F(1)
        for index, (parent, child) in enumerate(edges):
            if copies[index]:
                origin[child] = origin[parent]
                weight *= retention[index]
            else:
                weight *= 1 - retention[index]
        required = {}
        for tip, a in enumerate(observations, start=2):
            if a is None:
                continue
            ancestor = origin[tip]
            if ancestor in required and required[ancestor] != a:
                break
            required[ancestor] = a
        else:
            key = tuple(sum(a == b for a in required.values()) for b in A)
            result = add(result, {key: weight})
    return result


@cache
def word_term(word):
    result = UNIT
    for a in word:
        result = mul(result, mark(a))
    return result


@cache
def tkf_word_pair(first, second):
    # Reroot at the first tip. Survival/decay correspond to rho=1/2 and exp(-mu*t)=1/4.
    rho, death, survive, beta, copy = F(1, 2), F(2, 3), F(1, 4), F(1, 3), F(2, 3)

    @cache
    def descendants(old, new):
        if not old:
            return UNIT if not new else ZERO
        pieces = [scale(death, descendants(old[1:], new))]
        for count in range(1, len(new) + 1):
            b = new[0]
            match = add(scale(copy * (old[0] == b), UNIT), scale(1 - copy, mark(b)))
            head = add(scale(survive, match), scale(1 - survive - death, mark(b)))
            block = scale((1 - beta) * beta ** (count - 1), mul(head, word_term(new[1:count])))
            pieces.append(mul(block, descendants(old[1:], new[count:])))
        return add(*pieces)

    start = scale((1 - rho) * rho ** len(first), word_term(first))
    births = add(*(
        mul(scale((1 - beta) * beta ** j, word_term(second[:j])), descendants(first, second[j:]))
        for j in range(len(second) + 1)
    ))
    return mul(start, births)


def observed_objective(terms, p, beta):
    result = p[0] ** beta[0] * p[1] ** beta[1]
    for term in terms:
        result *= evaluate(term, p)
    return result


def check_tkf_em():
    words = ((), (0,), (1,), (0, 0), (0, 1), (1, 0), (1, 1))
    terms = [tkf_word_pair(x, y) for x, y in product(words, repeat=2)]
    for (x, y), term in zip(product(words, repeat=2), terms):
        assert term == tkf_word_pair(y, x)
        assert all(sum(exponent) <= len(x) + len(y) for exponent in term)
    beta = (2, 1)
    checked = 0
    for batch in (terms, terms[2:19], terms[15:40], [terms[0]], [terms[-1]]):
        for p in ((F(1, 3), F(2, 3)), (F(1, 2), F(1, 2)), (F(3, 4), F(1, 4))):
            count = tuple(sum(evaluate(term, p, a) / evaluate(term, p) for term in batch) for a in A)
            numerator = tuple(n + b for n, b in zip(count, beta))
            q = tuple(x / sum(numerator) for x in numerator)
            first = observed_objective(batch, p, beta)
            second = observed_objective(batch, q, beta)
            assert second >= first
            if q != p:
                assert second > first
            checked += 1
    return len(terms), checked


def solve(matrix, values):
    rows = [list(row) + [v] for row, v in zip(matrix, values)]
    for col in range(len(rows)):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        divisor = rows[col][col]
        rows[col] = [x / divisor for x in rows[col]]
        for i, row in enumerate(rows):
            if i != col:
                rows[i] = [x - row[col] * y for x, y in zip(row, rows[col])]
    return [row[-1] for row in rows]


def check_identification():
    q0 = F(2, 5)
    weights = (F(1, 5), F(1, 3), F(7, 15))
    ratios = (F(1, 7), F(2, 5), F(4, 5))
    p = (F(1, 5), F(4, 9), F(5, 7))

    def full_word(word):
        value = F(0)
        for prior, ratio, pa in zip(weights, ratios, p):
            for j in range(len(word)):
                z = prior * (1 - q0) * q0 ** j * (1 - ratio) * ratio ** (len(word) - 1 - j)
                z *= F(1, 2) ** j
                for a in word[j:]:
                    z *= pa if a == 0 else 1 - pa
                value += z
        return value

    design = [
        [
            prior * (1 - q0) * (1 - ratio) * sum(q0 ** (s - j) * ratio ** j for j in range(s + 1))
            for prior, ratio in zip(weights, ratios)
        ]
        for s in range(len(ratios))
    ]
    for a in A:
        empirical = [
            sum(full_word(word + (a,)) for word in product(A, repeat=s))
            for s in range(len(ratios))
        ]
        expected = list(p if a == 0 else tuple(1 - b for b in p))
        assert solve(design, empirical) == expected
    return 2 * len(ratios)


if __name__ == "__main__":
    counts = 0
    for evidence in product((None, *A), repeat=3):
        for retention in product((F(0), F(1, 3), F(1)), repeat=4):
            assert prune(evidence, retention) == literal(evidence, retention)
            counts += 1
    pairs, updates = check_tkf_em()
    print(f"{counts} exact visible-draw polynomials, {pairs} stationary TKF91 pairs, {updates} exact EM updates")
    print(f"{check_identification()} exact stationary raw-word profile coordinates recovered")
