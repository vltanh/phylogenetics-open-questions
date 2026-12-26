"""Compare placements and projection costs with direct enumeration."""

from fractions import Fraction as F
from itertools import combinations, product

from shift import greedy, score, shifts, solve


ALPHABET = "AB-"
D = dict(zip(product(ALPHABET, repeat=2), [0, 6, 2, 3, 0, 1, 1, 2, 0]))
METRIC = {(a, b): int(a != b) for a, b in product(ALPHABET, repeat=2)}


def projected(rows, table, fee):
    cost = 0
    for u, v in combinations(rows, 2):
        previous = None
        for a, b in zip(u, v, strict=True):
            if a == b == "-":
                continue
            cost += table[a, b]
            current = 1 if a == "-" else 2 if b == "-" else None
            if current and previous != current:
                cost += fee
            previous = current
    return cost


def brute(words, table, fee, one):
    n, width = len(words), len(words[0])
    best = None
    for offsets in product(range(2 if one else width*(n-1)+1), repeat=n):
        order = sorted(offsets)
        if order[0] or (one and order[-1] != 1):
            continue
        if any(b-a > width for a, b in zip(order, order[1:])):
            continue
        rows = ["-"*a+w+"-"*(order[-1]-a) for a, w in zip(offsets, words)]
        s = projected(rows, table, fee)
        if best is None or s < best:
            best = s
    return best


def shift_cases():
    for words in (("AA", "AB", "BA"), ("AA",)*3, ("AAA", "BBB", "AAB"), ("ABAB", "BABA", "ABAB")):
        for table in (D, METRIC):
            for fee in (0, F(1, 4)):
                for one in (False, True):
                    value, rows = shifts(words, table, F(1, 2), opening=fee, one=one)
                    assert value == projected(rows, table, fee) == brute(words, table, fee, one)
                    assert all(set(c) != {"-"} for c in zip(*rows))
                    assert tuple(r.strip("-") for r in rows) == words
                    if one:
                        assert all(r.count("-") == 1 for r in rows)
    assert shifts(("AAA", "BBB", "AAB"), D, 1, opening=F(1, 4))[0] == F(43, 2)
    assert shifts(("AAA", "BBB", "AAB"), D, 1, one=True, opening=F(1, 4))[0] == 27
    trial, rows = shifts(("AB", "BA"), D, 1, trial_size=2)
    assert trial == projected(rows, D, 0) == brute(("AB", "BA"), D, 0, False)


def sampled_cases():
    menus = (("A-B", "AB-"), ("BA-", "-BA"), ("AA-", "A-A"), ("-BB", "B-B"))
    n, m = len(menus), 2
    r = F(1, 5)

    def c(x, y):
        return sum(D[a, b] for a, b in zip(x, y))

    def rad(x, y):
        return 2*sum(a != b for a, b in zip(x, y))

    opt, y = min((score(z, c), z) for z in product(*menus))
    a = min(y, key=lambda u: sum(rad(v, u) for v in y))
    total = sum(rad(v, a) for v in y)
    assert n*total <= 8*opt
    tuples = list(product(range(n), repeat=m))
    errors = []
    for js in tuples:
        sample = [(j, y[j]) for j in js]
        x = greedy(menus, c, rad, a, sample, r)
        error = 0
        for i in range(n):
            for t in range(len(a)):
                for b in ALPHABET:
                    def change(j):
                        return (D[b, y[j][t]]-D[b, a[t]]) if j > i else 0
                    error += (F(n, m)*sum(map(change, js))-sum(map(change, range(n))))**2
        assert 2*r*(score(x, c)-opt) <= 4*r*r*total+error
        errors.append(error)
    assert m*sum(errors) <= len(tuples)*n*n*len(ALPHABET)*max(D.values())**2*total
    value, rows = solve(menus, D, F(1, 2), trial_size=m)
    assert value == score(rows, c) == opt


if __name__ == "__main__":
    shift_cases()
    sampled_cases()
    print("Shift optima, projection costs, sample errors and greedy comparisons agree.")
