#!/usr/bin/env python3
"""Finite models of the consensus axioms and exhaustive edit optimization."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import importlib.util


ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('consensus', ROOT / 'algorithms/consensus.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)


def base(x):
    return frozenset([c.pair(x), *(c.pair([i]) for i in x)])


def powerset(items):
    seq = list(items)
    return [frozenset(x for x, b in zip(seq, bits) if b)
            for bits in product((False, True), repeat=len(seq))]


X = frozenset(range(3))
I = frozenset(range(3))
B = base(X)
optional = {c.pair(s, h) for s in powerset(X) if s for h in powerset(X - s)} - B
systems = [B | t for t in powerset(optional) if c.compatible(X, B | t)]
ordinary = {a for a in optional if not a[1]}
reticulate = optional - ordinary
coalitions = powerset(I)
families = [w | {I} for w in powerset(set(coalitions) - {I, frozenset()})]
assert len(systems) == 52
assert all(c.compatible(X, f & g) for f, g in product(systems, repeat=2))


def expand(profile):
    y = X | {i + len(X) for i in I}
    return y, [f | base(y) | {c.pair(X | {i + len(X)})} for i, f in enumerate(profile)]


def mask_table():
    """Use a bit for each profile, ordered by its index in the Cartesian product."""
    all_bits = (1 << (len(systems) ** len(I))) - 1
    votes = {}
    for a in optional:
        marks = ''.join('1' if a in row else '0' for row in reversed(systems))
        columns = []
        for i in range(len(I)):
            block = len(systems) ** (len(I) - 1 - i)
            columns.append(int(''.join(bit * block for bit in marks) * len(systems) ** i, 2))
        votes[a] = {}
        for team in coalitions:
            indices = all_bits
            for j, col in enumerate(columns):
                indices &= col if j in team else all_bits ^ col
            votes[a][team] = indices
        assert sum(votes[a].values()) == all_bits

    def patterns(group, winning):
        # Different supporter sets of a fixed pair occupy disjoint profile bits.
        elected = {a: sum(votes[a][team] for team in winning) for a in group}
        result = {}
        for part in {f & group for f in systems}:
            indices = all_bits
            for a, flags in elected.items():
                indices &= flags if a in part else all_bits ^ flags
            result[part] = indices
        return result

    tables = []
    for winning in families:
        o = patterns(ordinary, winning)
        r = patterns(reticulate, winning)
        # For a specified ordinary part, enumerate compatible completions.
        allowed = {part: sum(r[f & reticulate] for f in systems if f & ordinary == part)
                   for part in o}
        tables.append((o, allowed))
    return tables, all_bits


def decode(index):
    reverse = []
    for _ in I:
        index, digit = divmod(index, len(systems))
        reverse.append(systems[digit])
    assert index == 0
    return reverse[::-1]


def vetoes(w):
    required = frozenset.intersection(*w)
    return required if all((team in w) == (required <= team) for team in coalitions) else None


def check_rules():
    tables, all_bits = mask_table()
    for i, j in product(range(len(families)), repeat=2):
        o, r = families[i], families[j]
        ordinary_part, allowed = tables[i][0], tables[j][1]
        safe = sum(flags & allowed[part] for part, flags in ordinary_part.items())
        assert c.admissible(I, o, r) == (safe == all_bits)
        if safe != all_bits:
            index = (all_bits ^ safe).bit_length() - 1
            profile = decode(index)
            assert not c.compatible(X, c.aggregate(profile, o, r))
            y, tagged = expand(profile)
            assert len(set(tagged)) == len(I)
            assert all(c.compatible(y, row) for row in tagged)
            assert not c.compatible(y, c.aggregate(tagged, o, r))
            continue

        meet = all(((a & b) in w) == (a in w and b in w)
                   for a, b in product(coalitions, repeat=2) for w in (o, r))
        s, t = vetoes(o), vetoes(r)
        assert meet == bool(s and t and s <= t)
        anon = all((a in w) == (b in w) for a, b in product(coalitions, repeat=2)
                   if len(a) == len(b) for w in (o, r))
        if anon:
            assert all(2 * len(a) > len(I) for a in o)
            assert all(3 * len(a) > 2 * len(I) for a in r)
        assert (anon and meet) == (o == r == {I})
        profile = decode(i * len(families) + j)
        y = X | {10, 11}
        extended = [row | base(y) for row in profile]
        elected = c.aggregate(profile, o, r)
        assert c.aggregate(extended, o, r) == elected | base(y)
        if o == r == {I}:
            for a, b in product(I, repeat=2):
                pooled = [row if v not in {a, b} else profile[a] & profile[b]
                          for v, row in enumerate(profile)]
                assert c.aggregate(pooled, o, r) == elected == frozenset.intersection(*profile)


def check_small():
    for x in [frozenset({0}), frozenset({0, 1})]:
        f = base(x)
        rows = [f]
        if len(x) == 2:
            rows += [f | {c.pair({i}, x - {i})} for i in x]
        for w in families:
            ok = all(c.compatible(x, c.aggregate(p, w, w))
                     for p in product(rows, repeat=len(I)))
            assert ok == (len(x) == 1 or all(a & b for a, b in product(w, repeat=2)))


def check_cutoffs():
    for m in range(1, 8):
        voters = frozenset(range(m))
        teams = powerset(voters)
        for i, j in product(range(m), repeat=2):
            p, q = Q(i, m), Q(j, m)
            o = {a for a in teams if len(a) > m * p}
            r = {a for a in teams if len(a) > m * q}
            assert c.fixed_size(m, p, q) == c.admissible(voters, o, r)
    voters = frozenset(range(5))
    o = {a for a in powerset(voters) if len(a) in {3, 5}}
    assert c.admissible(voters, o, {voters})
    clade = c.pair({0, 1})
    for k in (3, 4):
        rows = [B | {clade} if i < k else B for i in range(5)]
        assert (clade in c.aggregate(rows, o, {voters})) == (k == 3)
    # Strict inequality with discrete support permits p > q for some m.
    assert c.fixed_size(3, Q(3, 4), Q(2, 3))
    assert not c.fixed_size(4, Q(3, 4), Q(2, 3))


def check_prices():
    domain = {B | t for g in systems for t in powerset(g - B)}
    for t in powerset(optional):
        f = B | t
        assert (f in domain) == (c.compatible(X, c.complete(f)) and
                                  c.compatible(X, c.prune(f)))
    for f in domain:
        missing = c.complete(f) - f
        for base_add, base_drop in product(range(3), repeat=2):
            def add(a):
                return Q(base_add * len(a[0]), 2)

            def drop(a):
                return Q(base_drop * len(a[0]), 1)

            def cost(g):
                return sum(map(add, g - f)) + sum(map(drop, f - g))

            best = min(map(cost, systems))
            optima = {g for g in systems if cost(g) == best}
            result, price = c.mixed(f, add, drop)
            assert price == best and frozenset(result) in optima
            if base_add and base_drop:
                choices = {frozenset(c.prune(f | t)) for t in powerset(missing)}
                assert optima == {g for g in choices if cost(g) == best}

    # Disjoint clades allow independent decisions for groups sharing a stem.
    y = frozenset(range(8))
    u, v = frozenset({0, 1}), frozenset({4, 5})
    first = {c.pair({x}, u) for x in (2, 3)}
    second = {c.pair({x}, v) for x in (6, 7)}
    f = base(y) | first | second
    assert c.compatible(y, c.complete(f)) and c.compatible(y, c.prune(f))
    result, price = c.mixed(f, lambda d: Q(3, 2) if d[0] == u else Q(7, 3), lambda _: 1)
    assert result == base(y) | first | {c.pair(u)} and price == Q(7, 2)


if __name__ == '__main__':
    check_rules()
    check_small()
    check_cutoffs()
    check_prices()
    print('PASS coalition families, ballot profiles, distinct tests, thresholds and edit costs')
