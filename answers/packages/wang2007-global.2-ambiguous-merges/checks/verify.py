"""Exact arithmetic checks for robust super-quartet merge branching."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from finite_cfn import evaluate, grids
from superquartet import (contrast, feasible, inequalities, merge, normalize,
                          score_rows, split_index, topology, traces)

TABLE = {
    ('(A,B)', 'C', 'D', 'E'): (4, 5, 4),
    ('(A,B)', 'C', 'D', 'F'): (7, 6, 7),
    ('(A,B)', 'C', 'E', 'F'): (2, 4, 6),
    ('(A,B)', 'D', 'E', 'F'): (3, 5, 1),
    'ABCD': (1, 1, 3), 'ABCE': (5, 2, 1), 'ABCF': (7, 4, 5),
    'ABDE': (7, 4, 1), 'ABDF': (5, 3, 4), 'ABEF': (5, 4, 6),
    'ACDE': (2, 2, 2), 'ACDF': (2, 6, 2), 'ACEF': (6, 5, 2),
    'ADEF': (2, 7, 7), 'BCDE': (5, 1, 5), 'BCDF': (7, 6, 6),
    'BCEF': (5, 3, 1), 'BDEF': (6, 2, 1),
}
TABLE = {tuple(q): raw for q, raw in TABLE.items()}
SHARED = tuple('CDEF')
INITIAL = tuple('ABCDEF')


def box(q):
    if q == SHARED:
        return (F(1, 2), 1, 1), (3, 1, 1)
    return (TABLE.get(q, (1, 2, 3)),) * 2


def affine(state, varying=SHARED):
    rows = {}
    for pair, row in score_rows(state).items():
        base = sum((normalize(box(q)[0])[i] for q, i in row.items() if q != varying), F(0))
        i = row.get(varying)
        rows[pair] = (base, 0) if i is None else ((base, 1) if i == 0 else (base+F(1,2), -F(1,2)))
    return rows


def affine_trace(state, point):
    trace = []
    while len(state) > 3:
        scores = affine(state)
        best = min(scores, key=lambda pair: (-(scores[pair][0] + point*scores[pair][1]), pair))
        trace.append((state, best))
        state = merge(state, best)
    return tuple(trace)


def arrangement_check():
    result = set(traces(INITIAL, box))
    first = (INITIAL, tuple('AB'))
    second = (merge(*first), tuple('CD'))
    shown = {q: box(q) for s, _ in (first, second) for q in combinations(s, 4)}
    assert feasible(inequalities(shown, (first,)))
    assert feasible(inequalities(shown, (second,)))
    assert not feasible(inequalities(shown, (first, second)))
    assert affine_trace(INITIAL, F(1, 4))[0] == first
    assert affine_trace(second[0], F(3, 5))[0] == second
    one = affine(first[0])
    assert one[tuple('EF')][1] - one[first[1]][1] == 1
    assert one[first[1]][0] - one[tuple('EF')][0] == F(4247, 9360)
    two = affine(second[0])
    for rival in two:
        gap = two[second[1]][1] - two[rival][1]
        if gap > 0 and (two[rival][0] - two[second[1]][0]) / gap == F(97, 180):
            break
    else:
        raise AssertionError('second threshold witness absent')
    limits = {F(1,5), F(3,5)}
    states = {INITIAL}
    for _ in range(len(INITIAL)-3):
        following = set()
        for state in states:
            rows = affine(state)
            for (a,b), (c,d) in combinations(rows.values(),2):
                if b != d and min(limits) <= (c-a)/(b-d) <= max(limits):
                    limits.add((c-a)/(b-d))
            following.update(merge(state, pair) for pair in rows)
        states = following
    ends = sorted(limits)
    samples = limits | {(a+b)/2 for a,b in zip(ends, ends[1:])}
    assert result == {affine_trace(INITIAL, p) for p in samples}
    print(f'Shared-box fixture: {len(samples)} arrangement probes, {len(result)} exact traces, '
          f'{len({topology(INITIAL,t) for t in result})} topologies; second blocking rival {rival}.')


def box_geometry():
    rng = Random(24146)
    sample_count = 0
    for _ in range(160):
        lo = tuple(rng.randrange(1, 12) for _ in range(3))
        hi = tuple(a + rng.randrange(9) for a in lo)
        left, right = rng.choice(list(product((None,0,1,2), repeat=2)))
        lrow = {0:left} if left is not None else {}
        rrow = {0:right} if right is not None else {}
        low, high = contrast({0:(lo,hi)}, lrow, rrow)
        samples = tuple(tuple(F(a + b,2) for a,b in zip(raw1,raw2))
                        for raw1 in product(*zip(lo,hi)) for raw2 in product(*zip(lo,hi)))
        for raw in samples:
            p = normalize(raw)
            value = (p[left] if left is not None else 0) - (p[right] if right is not None else 0)
            assert low <= value <= high
            assert all(lo[i]*p[j] <= hi[j]*p[i] for i,j in product(range(3), repeat=2))
            assert max(F(lo[i],p[i]) for i in range(3)) <= min(F(hi[i],p[i]) for i in range(3))
            sample_count += 1
    assert feasible([({0:1}, 0, False), ({0:-1}, 0, False)])
    assert not feasible([({0:1}, 0, True), ({0:-1}, 0, False)])
    four = tuple('ABCD')
    identical = lambda q: ((1,1,1),(11,11,11))
    assert len({topology(four, t) for t in traces(four, identical)}) == 3
    tied = lambda q: ((1,1,1),(1,1,1))
    assert len(list(traces(four, tied))) == 1
    print(f'Box geometry: {sample_count} exact samples, strict ties, and three four-leaf resolutions.')


def all_targets():
    initial = tuple('ABCDE')
    topologies = set()
    for a, b in combinations(tuple(combinations(initial, 2)), 2):
        if set(a) & set(b):
            continue

        def point_box(q):
            representative = {component: next(c for c in component if c in initial)
                              for component in q}
            for cherry in (a,b):
                if set(cherry) <= set(representative.values()):
                    pair = tuple(c for c in q if representative[c] in cherry)
                    index = split_index(q, pair)
                    break
            else:
                raise AssertionError('At least one target cherry must remain in the quartet')
            raw = tuple(F(1001,1000) if i == index else 1 for i in range(3))
            return raw, raw

        trace, = traces(initial, point_box)
        expected = frozenset(min(cherry, tuple(sorted(set(initial)-set(cherry)))) for cherry in (a,b))
        assert topology(initial, trace) == expected
        topologies.add(expected)
    assert len(topologies) == 15
    print('Cherry construction: all 15 five-leaf topologies with common intervals [1,1.001].')


def cfn():
    weights = (1, 1, 0, 1, 2, 1, 2, 1, 0, 0, 0, 0, 1, 0, 2, 0)
    q4, full = evaluate(weights, *grids())
    initial = tuple('ABCDE')
    fixed = {}
    for q, profile in q4.items():
        fixed[tuple(initial[i] for i in q)] = tuple(profile.values())
    for cherries, value in full.items():
        for left, right in (cherries, cherries[::-1]):
            join = '('+','.join(initial[i] for i in left)+')'
            rest = tuple(i for i in range(5) if i not in left)
            q = (join, *(initial[i] for i in rest))
            fixed.setdefault(q, [0]*3)[next(i for i, v in enumerate(rest) if v not in right)] = value
    point = lambda q: (tuple(fixed[q]),) * 2
    ordinary, = traces(initial, point)
    elected = ordinary[0][1]
    optima = [c for c in full if full[c] == max(full.values())]
    assert elected == tuple('AE') and optima == [((0,1), (2,3))]
    assert topology(initial, ordinary) == {tuple('AE'), tuple('ABE')}
    ratio = F(full[optima[0]], max(value for c,value in full.items() if (0,4) in c))
    assert F(1046,1000) < ratio < F(1047,1000)

    # Find a single relaxed quartet containing AB; all other profiles are fixed.
    for q in sorted(fixed):
        if not {'A','B'}.issubset(q):
            continue
        for factor in (F(11,10), F(5,4), F(3,2), 2, 4):
            def broaden(key):
                lower, upper = point(key)
                if key == q:
                    upper = (lower[0]*factor,*lower[1:])
                return lower, upper
            outputs = {topology(initial, t) for t in traces(initial, broaden)}
            if {tuple('AB'), tuple('ABE')} in outputs:
                print(f'CFN fixture: global profile ratio {float(ratio):.9f}; '
                      f'{q} first-score upper multiplier {factor}; {len(outputs)} output topologies.')
                return
    raise AssertionError('No single-quartet relaxation returned the global optimum')


if __name__ == '__main__':
    arrangement_check()
    box_geometry()
    all_targets()
    cfn()
