"""Sum-of-pairs minimization over finite row choices by exact rational arithmetic."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, prod


def score(rows, cost):
    return sum(cost(a, b) for a, b in combinations(rows, 2))


def greedy(options, cost, radius, anchor, sample, penalty):
    """One pass with the estimated future contribution centered at anchor."""
    n = len(options)
    scale = F(n, len(sample))
    rows = []
    for i, choices in enumerate(options):
        def value(u):
            base = cost(u, anchor)
            past = sum(cost(v, u) for v in rows)
            change = sum(cost(u, v)-base for j, v in sample if i < j)
            return past+(n-i-1)*base+scale*change+penalty*radius(u, anchor)
        rows.append(min(choices, key=value))
    return tuple(rows)


def direct(options, cost):
    return min((score(z, cost), z) for z in product(*options))


def solve(options, table, eps, *, label=None, fee=0, trial_size=None):
    """Choose one string per row. Optional trial_size is for experiments."""
    eps, fee = F(eps), F(fee)
    if not options or not all(options) or eps <= 0 or fee < 0:
        raise ValueError("need nonempty rows, positive epsilon and a nonnegative fee")
    if trial_size is not None and (type(trial_size) is not int or trial_size <= 0):
        raise ValueError("trial_size must be a positive integer")
    if label is None:
        label = lambda _: 0
    pool = [(i, v) for i, choices in enumerate(options) for v in choices]
    if len({len(v) for _, v in pool}) != 1:
        raise ValueError("all representatives must have the same width")
    alphabet = set().union(*(set(v) for _, v in pool))
    d = {(a, b): F(table[a, b]) for a, b in product(alphabet, repeat=2)}
    if any((z != 0 if a == b else z <= 0) for (a, b), z in d.items()):
        raise ValueError("expected zero diagonal and positive off-diagonal")
    unit = min((z for z in d.values() if z > 0), default=F(1))
    maximum = max(d.values(), default=F(0))/unit
    k = len(alphabet)*maximum**2 + (fee/unit)**2
    size = trial_size or max(1, ceil(256*k/eps**2))
    n = len(options)

    def cost(x, y):
        return sum(d[a, b] for a, b in zip(x, y)) + fee*(label(x) != label(y))

    def radius(x, y):
        return 2*(sum(a != b for a, b in zip(x, y))+(label(x) != label(y)))

    if trial_size is None and (size >= n or prod(map(len, options)) <= len(pool)**size):
        return direct(options, cost)

    best = None
    for sample in combinations_with_replacement(pool, size):
        observed = dict(sample)
        if any(observed[i] != v for i, v in sample):
            continue
        for anchor in dict.fromkeys(v for _, v in pool):
            rows = greedy(options, cost, radius, anchor, sample, unit*eps*n/32)
            value = score(rows, cost)
            if best is None or value < best[0]:
                best = value, rows
    return best


def shifts(words, table, eps, *, one=False, opening=0, trial_size=None):
    """Gap-0, or strict gap-0-1 when one is true. A dash denotes a gap."""
    if not words or not words[0] or len({len(w) for w in words}) != 1 or any("-" in w for w in words):
        raise ValueError("expected nonempty, equal length, ungapped words")
    n = len(words)
    if one and n < 2:
        raise ValueError("strict gap-0-1 requires both orientations")
    slack = 1 if one else (n-1)*len(words[0])
    menus = [[("-"*s)+w+("-"*(slack-s)) for s in range(slack+1)] for w in words]
    start = lambda s: len(s)-len(s.lstrip("-"))
    cases = permutations(range(n), 2) if one else [(None, None)]
    best = None
    for i, j in cases:
        choices = menus.copy()
        if one:
            choices[i], choices[j] = menus[i][:1], menus[j][1:]
        val, rows = solve(choices, table, eps, label=start if opening else None,
                          fee=2*F(opening), trial_size=trial_size)
        if best is None or val < best[0]:
            best = val, rows
    val, rows = best
    nonempty = [col for col in zip(*rows) if set(col) != {"-"}]
    return val, tuple(map("".join, zip(*nonempty)))
