#!/usr/bin/env python3
"""Independent finite checks; these support but do not replace the proofs."""
from __future__ import annotations
import itertools
import json
import random
from collections import deque
from ghost_merge import (BASE, LEFT, RIGHT, pairs, event, update, merge_profiles,
                         projected_score, columnize)


def private(n, pair, mode):
    col = ['~'] * n
    i, j = pair
    col[i] = '-' if mode == RIGHT else 'A'
    col[j] = '-' if mode == LEFT else 'A'
    return tuple(col)


def raw_run(n, cols, start=None):
    es = pairs(n)
    state = [BASE] * len(es) if start is None else list(start)
    for col in cols:
        for k, (i, j) in enumerate(es):
            value = event(col[i], col[j])
            if value is not None:
                state[k] = value
    return tuple(state)


def brute_merges(ac, bc, p, q):
    if not ac and not bc:
        yield []
        return
    if ac:
        for suffix in brute_merges(ac[1:], bc, p, q):
            yield [ac[0] + ('-',)*q] + suffix
    if bc:
        for suffix in brute_merges(ac, bc[1:], p, q):
            yield [('-',)*p + bc[0]] + suffix
    if ac and bc:
        for suffix in brute_merges(ac[1:], bc[1:], p, q):
            yield [ac[0] + bc[0]] + suffix


def rows_from_cols(cols, n):
    return [''.join(c[i] for c in cols) for i in range(n)]


def check_private():
    count = 0
    for n in range(5):
        es = pairs(n)
        for target in itertools.product(range(3), repeat=len(es)):
            cols = [private(n, p, m) for p, m in zip(es, target)]
            for initial in [(BASE,)*len(es), (LEFT,)*len(es), (RIGHT,)*len(es)]:
                assert raw_run(n, cols, initial) == target
                count += 1
    return count


def check_quotient():
    es = pairs(3)
    total = 0
    for bits in itertools.product(range(2), repeat=2*len(es)):
        opens = tuple((bits[2*k], bits[2*k+1]) for k in range(len(es)))
        extends = ((1, 3),) * len(es)
        signatures = {}
        canonical_signatures = {}
        for state in itertools.product(range(3), repeat=len(es)):
            qstate = tuple(s if s and opens[k][s-1] else BASE for k,s in enumerate(state))
            signature = tuple(update(state, private(3, p, m), es, opens, extends)[1]
                              for p in es for m in (LEFT, RIGHT))
            signatures.setdefault(signature, []).append(state)
            if qstate in canonical_signatures:
                assert canonical_signatures[qstate] == signature
            canonical_signatures[qstate] = signature
            total += 1
        expected = 1
        for left, right in opens:
            expected *= 1 + bool(left) + bool(right)
        assert len(signatures) == len(canonical_signatures) == expected
    return total


def check_projection():
    n = 3
    es = pairs(n)
    opens, extends = ((2, 3),)*len(es), ((1, 2),)*len(es)
    alphabet = tuple(itertools.product('A-~', repeat=n))
    count = 0
    for length in range(4):
        for cols in itertools.product(alphabet, repeat=length):
            state, cost = (BASE,)*len(es), 0
            for col in cols:
                state, delta = update(state, col, es, opens, extends, mismatch=2)
                cost += delta
            assert cost == projected_score(rows_from_cols(cols, n), (2, 3), (1, 2), 2)
            count += 1
    return count


def check_ordinary():
    sizes = {}
    checked = 0
    for n in range(5):
        es = pairs(n)
        alphabet = tuple(itertools.product('A-', repeat=n))
        initial = (BASE,)*len(es)
        queue = deque([initial])
        reached = {initial}
        while queue:
            state = queue.popleft()
            for col in alphabet:
                next_state = raw_run(n, [col], state)
                if next_state not in reached:
                    reached.add(next_state)
                    queue.append(next_state)
                checked += 1
        timestamp_states = set()
        for stamps in itertools.product(range(n+1), repeat=n):
            stamp_state = tuple(BASE if stamps[i] == stamps[j] else
                                LEFT if stamps[i] > stamps[j] else RIGHT for i,j in es)
            timestamp_states.add(stamp_state)
            cols = [tuple('A' if stamps[i] == t else '-' for i in range(n))
                    for t in range(1,n+1)]
            assert raw_run(n, cols) == stamp_state
        assert reached == timestamp_states
        sizes[n] = len(reached)
    assert sizes == {0:1, 1:1, 2:3, 3:13, 4:75}
    cyclic = (LEFT, RIGHT, LEFT)  # pairs 01,02,12: 0>1>2>0
    assert cyclic not in {tuple(BASE if t[i] == t[j] else LEFT if t[i] > t[j] else RIGHT
                               for i,j in pairs(3)) for t in itertools.product(range(4), repeat=3)}
    assert raw_run(3, [private(3,p,m) for p,m in zip(pairs(3), cyclic)]) == cyclic
    return {'transitions': checked, 'ordinary_state_counts': sizes}


def check_merges():
    alphabet = 'AB-~'
    words = [''] + [x for x in alphabet] + [''.join(x) for x in itertools.product(alphabet, repeat=2)]
    cases = [([a], [b]) for a in words for b in words]
    rng = random.Random(271828)
    for p,q in [(2,1),(1,2),(2,2),(3,2)]:
        for _ in range(35):
            m, l = rng.randrange(4), rng.randrange(4)
            a = [''.join(rng.choice(alphabet) for _ in range(m)) for _ in range(p)]
            b = [''.join(rng.choice(alphabet) for _ in range(l)) for _ in range(q)]
            cases.append((a,b))
    counts = {'instances': 0, 'enumerated_merges': 0}
    for a,b in cases:
        for opening in [(2,3),(0,3),(2,0),(0,0)]:
            out = merge_profiles(a,b,opening,(1,2),2)
            ac,bc = columnize(a),columnize(b)
            candidates = []
            for cols in brute_merges(ac,bc,len(a),len(b)):
                rows = rows_from_cols(cols,len(a)+len(b))
                candidates.append(projected_score(rows,opening,(1,2),2))
                counts['enumerated_merges'] += 1
            assert out['cost'] == min(candidates)
            assert out['cost'] == projected_score(out['rows'],opening,(1,2),2)
            assert out['maximum_states_at_cell'] <= out['memory_factor_bound']
            counts['instances'] += 1
    return counts


def check_no_window():
    count=0
    es=pairs(2)
    for k in range(101):
        ghost=[('~','A')]*k
        h=[private(2,es[0],BASE)]+ghost
        g=[private(2,es[0],LEFT)]+ghost
        assert h[1:] == g[1:]
        assert all(any(x not in '-~' for x in col) for col in h+g)
        probe=private(2,es[0],LEFT)
        a=update(raw_run(2,h),probe,es,((4,7),),((1,3),))[1]
        b=update(raw_run(2,g),probe,es,((4,7),),((1,3),))[1]
        assert a-b == 4
        count += 1
    return count


def main():
    result={'private_program_instances':check_private(),
            'quotient_assignments':check_quotient(),
            'projection_histories':check_projection(),
            'ordinary':check_ordinary(),
            'profile_merging':check_merges(),
            'equal_window_examples':check_no_window(),
            'status':'all exact arithmetic checks passed'}
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
