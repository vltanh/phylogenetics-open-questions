"""Exact generator identities and independent full-identity enumeration."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product

from long_indel import alignment_interval, column_factor, gap_polynomial, one_tick, Rates


def check_split(rates):
    tests = 0
    for anchors in (1, 2, 3):
        modes = ('left',) + ('inside',)*(anchors-1) + ('right',)
        for lengths in product(range(3), repeat=anchors+1):
            gaps = tuple((0,)*n for n in lengths)

            def concatenate(gaps):
                return tuple(x for j, gap in enumerate(gaps) for x in (gap+((j+1,) if j < anchors else ())))

            full = concatenate(gaps)
            full_events = defaultdict(F)
            for birth, pos, size, mass in rates.jumps(len(full), 'full'):
                removed = full[pos:pos+size]
                if birth:
                    target = full[:pos]+(0,)*size+full[pos:]
                elif any(removed):
                    continue
                else:
                    target = full[:pos]+full[pos+size:]
                full_events[target] += mass
            split_events = defaultdict(F)
            for i, (gap, mode) in enumerate(zip(gaps, modes)):
                for birth, pos, size, mass in rates.jumps(len(gap), mode):
                    if birth:
                        target = gap[:pos]+(0,)*size+gap[pos:]
                    else:
                        target = gap[:pos]+gap[pos+size:]
                    split_events[concatenate(gaps[:i]+(target,)+gaps[i+1:])] += mass
            assert full_events == split_events
            assert rates.exit(len(full), 'full') == (
                rates.total*anchors + rates.excess + sum(rates.exit(n, m) for n, m in zip(lengths, modes))
            )
            tests += 1
    return tests


def independent(rates, mode, cap, parent, times, wanted, ticks):
    """Enumerate physical positions and assign observed labels only at the leaves."""
    nu = max(rates.exit(n, mode) for n in range(cap+1))
    children = tuple(tuple(i for i, p in enumerate(parent) if p == v) for v in range(len(parent)))

    @cache
    def branch(v, start):
        result = defaultdict(F)
        states = {start: F(1)}
        coefficient = F(1)
        for tick in range(ticks+1):
            for word, value in states.items():
                result[word] += coefficient*value
            if tick == ticks:
                break
            nxt = defaultdict(F)
            for word, value in states.items():
                n = len(word)
                nxt[word] += value*(1-rates.exit(n, mode)/nu)
                for ins, p, k, mass in rates.jumps(n, mode):
                    if ins and n+k <= cap:
                        unique = tuple((v, tick, p, k, i) for i in range(k))
                        nxt[word[:p]+unique+word[p:]] += value*mass/nu
                    if not ins:
                        nxt[word[:p]+word[p+k:]] += value*mass/nu
            states = nxt
            coefficient *= nu*times[v]/(tick+1)
        return result

    @cache
    def subtree(v, word):
        if v in wanted:
            return {((v, word),): F(1)} if len(word) == len(wanted[v]) else {}
        result = {(): F(1)}
        for child in children[v]:
            descend = defaultdict(F)
            for target, mass in branch(child, word).items():
                for data, value in subtree(child, target).items():
                    descend[data] += mass*value
            result = {a+b: p*q for (a,p),(b,q) in product(result.items(), descend.items())}
        return result

    def matches(observations):
        observed = {}
        for leaf, word in observations:
            for mark, identity in zip(wanted[leaf], word):
                if mark in observed and observed[mark] != identity:
                    return False
                observed[mark] = identity
        return len(set(observed.values())) == len(observed)

    return sum(
        (1-rates.rho)*rates.rho**n*value
        for n in range(cap+1)
        for emitted, value in subtree(0, tuple((-1, i) for i in range(n))).items()
        if matches(emitted)
    )


def verify():
    rho = F(1, 3)
    r = Rates(rho, (F(1, 2), F(1, 5), F(1, 8)))
    checks = check_split(r)
    for mode in ('full', 'left', 'right', 'inside'):
        for n in range(5):
            for birth, pos, k, rate in r.jumps(n, mode):
                if birth:
                    reverse = next(q for ins, p, w, q in r.jumps(n+k, mode) if not ins and p == pos and w == k)
                    assert rho**n * rate == rho**(n+k)*reverse

    # A length-two insertion is followed by a length-two deletion spanning
    # its final residue and the neighboring ancestral position.
    upper = max(r.exit(n, 'inside') for n in range(4))
    assert one_tick(r, 'inside', 3, (1, 2), (1,), frozenset(), upper)[(2, 0, 1), frozenset({2})] > 0
    assert one_tick(r, 'inside', 3, (1, 2), (2, 0, 1), frozenset({2}), upper)[(2,), frozenset({2})] > 0

    two = (-1, 0, 0)
    three = (-1, 0, 0, 2, 2)
    tp = (F(0), F(1, 4), F(1, 3), F(1, 5), F(1, 6))
    tests = [
        (two, tp[:3], {1: (1,), 2: (1,)}, 2),
        (two, tp[:3], {1: (1,), 2: (2,)}, 2),
        (two, tp[:3], {1: (1, 2), 2: (2,)}, 2),
        (three, tp, {1: (1,), 3: (1,), 4: (2,)}, 1),
        (three, tp, {1: (2,), 3: (1, 2), 4: (1,)}, 1),
    ]
    for mode in ('full', 'left', 'right', 'inside'):
        for parent, times, data, ticks in tests:
            actual, _ = gap_polynomial(r, mode, 2, parent, times, data, ticks)
            assert actual == independent(r, mode, 2, parent, times, data, ticks)

    data = {1: (1, 2, 4), 3: (1, 3, 4), 4: (1, 4)}
    first = alignment_interval(r, 2, three, tp, data, 6)
    second = alignment_interval(r, 4, three, tp, data, 10)
    assert 0 < first[0] <= second[0] <= second[1] <= first[1] < 1
    composition = {'A': F(1, 2), 'C': F(1, 2)}
    kernel = {(a, b): int(a == b) for a, b in product(composition, repeat=2)}
    assert column_factor(three, data, {1:'ACA', 3:'AAC', 4:'AA'}, composition, (None,)+(kernel,)*4) == 0
    assert column_factor(three, data, {1:'ACA', 3:'AAA', 4:'AA'}, composition, (None,)+(kernel,)*4) == F(1,16)
    print(f"Verified {checks} anchor-generator factorizations, 20 full-identity comparisons, overlapping events and nested likelihood bounds.")
    example = Rates(F(1, 4), r.deletion)
    simpler = {1: (1, 2, 4), 3: (1, 4), 4: (1, 4)}
    lo, hi = alignment_interval(example, 5, three, tp, simpler, 12)
    assert F(22947, 10**8) < lo <= hi < F(23696, 10**8)
    assert hi < F(1033, 1000)*lo
    print("Three-tip indel likelihood interval:", float(lo), float(hi))


if __name__ == '__main__':
    verify()
