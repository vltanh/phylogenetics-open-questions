"""Count unlabelled rooted binary Colless minimizers by a dyadic-offset expansion."""
from functools import cache


@cache
def digit_total(n):
    """Sum the binary digit sums of 0 through n-1 by counting set bits by column."""
    total = 0
    bit = 1
    while bit < n:
        pairs, tail = divmod(n, 2 * bit)
        total += pairs * bit + max(tail - bit, 0)
        bit *= 2
    return total


@cache
def splits(s):
    """All pairs of positive child mark counts that attain Graham's bound."""
    remainder = s
    smaller = 0
    pairs = []
    while remainder > 1:
        # Pick N < remainder <= 2N. Each positive reflected split translates
        # by remainder-N, and the zero split supplies the first new pair.
        half = 1 << ((remainder-1).bit_length()-1)
        increase = remainder-half
        smaller += increase
        pairs.append((smaller, s-smaller))
        remainder = half-increase
    return tuple(pairs)


def advance(previous):
    """Count canonical optimal placements at the next height for all trackable offsets."""
    current = list(previous)
    for s in range(2, len(previous)):
        for a, b in splits(s):
            if a == b:
                current[s] += previous[a] * (previous[a]+1) // 2
            else:
                current[s] += previous[a] * previous[b]
    return current


@cache
def coefficients(s):
    """Return the coefficients multiplying choose(h,j) in the offset-s polynomial."""
    if s < 0:
        raise ValueError("the offset must be nonnegative")
    if s < 2:
        return (1,)
    row = [1, 1] + [0]*(s-1)
    values = []
    for i in range(s):
        values.append(row[s])
        if i+1 < s:
            row = advance(row)
    terms = []
    while values:
        terms.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return tuple(terms)


def dyadic_count(h, s):
    """Count minimizers on 2^h+s leaves without materializing the tree size class."""
    if h < 0 or s < 0 or s > 1 << h:
        raise ValueError("expected h>=0 and 0<=s<=2^h")
    r = min(s, (1 << h) - s)
    total, choose = 0, 1
    for j, c in enumerate(coefficients(r)):
        total += c * choose
        if j == h:
            break
        choose = choose * (h-j) // (j+1)
    return total


def count(n):
    """Count all unordered shapes minimizing Colless among rooted binary n-leaf trees."""
    if n < 1:
        raise ValueError("a tree must have at least one leaf")
    h = n.bit_length()-1
    return dyadic_count(h, n-(1 << h))


def substitution_coefficients(s):
    """Evaluate the closed polynomial-operator formula with exact rational coefficients.

    A monomial is the sorted tuple of its variable indices. X_1 is already fixed
    to one, so the empty tuple represents a constant. This version is intended
    for inspecting the coefficients at modest offsets.
    """
    from collections import defaultdict
    from fractions import Fraction

    def variable(i):
        return (i,) if i > 1 else ()

    def transfer_at(i):
        terms = defaultdict(Fraction)
        terms[variable(i)] = 1
        for a, b in splits(i):
            if a == b:
                terms[variable(a) + variable(b)] += Fraction(1, 2)
                terms[variable(a)] += Fraction(1, 2)
            else:
                terms[variable(a) + variable(b)] += 1
        return terms

    def multiply(p, q):
        result = defaultdict(Fraction)
        for m, x in p.items():
            for n, y in q.items():
                result[tuple(sorted(m+n))] += x*y
        return result

    @cache
    def substitute(m):
        product = {(): 1}
        for i in m:
            product = multiply(product, transfer_at(i))
        return product

    if s < 0:
        raise ValueError("the offset must be nonnegative")
    if s <= 1:
        return (1,)
    polynomial = {variable(s): 1}
    answer = []
    for _ in range(s):
        answer.append(polynomial.get((), 0))
        difference = defaultdict(Fraction)
        for monomial, c in polynomial.items():
            difference[monomial] -= c
            for new, v in substitute(monomial).items():
                difference[new] += c*v
        polynomial = {m: c for m, c in difference.items() if c}
    assert not polynomial
    return tuple(answer)
