#!/usr/bin/env python3
"""Independent exact-rational enumeration checks; no numerical optimizer or Lean needed."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
from ptp_exact import Tree, State, extrema, profile, parse_newick, solve


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((l, r) for a in range(1, n) for l in shapes(a) for r in shapes(n-a))


def instantiate(shape, lengths):
    labels = iter('abcdefghijklmnopqrstuvwxyz')
    vals = iter(lengths)
    def rec(s):
        if s is None:
            return Tree(next(labels))
        a, b = F(next(vals)), F(next(vals))
        return Tree('', rec(s[0]), rec(s[1]), a, b)
    return rec(shape)


def all_cuts(t):
    # Independently enumerate actual frontier partitions, without endpoint pruning.
    out = [State(0, F(0), t)]
    if t.left is not None:
        for x in all_cuts(t.left):
            for y in all_cuts(t.right):
                out.append(State(x.count+y.count+1, x.length+y.length+t.a+t.b, t, x, y))
    return out


def pair_work(t):
    if t.left is None:
        return 0
    return pair_work(t.left) + pair_work(t.right) + (t.left.internal+1)*(t.right.internal+1)


def check_tree(t):
    cuts, table = all_cuts(t), extrema(t)
    for k, (lo, hi) in table.items():
        possible = [s.length for s in cuts if s.count == k]
        assert lo.length == min(possible) and hi.length == max(possible)
        assert lo.count == hi.count == k
        assert len(lo.species()) == len(hi.species()) == k+1
    assert set(table) == set(s.count for s in cuts)
    assert pair_work(t)*2 == t.internal*(t.internal+1)
    for ordered in (False, True):
        full = max(profile(t, s, ordered) for s in cuts)
        reduced = profile(t, solve(t, ordered), ordered)
        assert full == reduced
        for k in table:
            assert profile(t, solve(t, ordered, k+1), ordered) == max(
                profile(t, s, ordered) for s in cuts if s.count == k)


def local_greedy(t, outside_count=0, outside_length=F(0)):
    """Independent transcription of Kapli et al. §2.1, zero branch cutoff.

    It is not imported from or asserted to reproduce all behavior of the upstream C
    executable (LRT, rounding, threshold treatment, and tie conventions excluded).
    """
    out = {0: State(0, F(0), t)}
    if t.left is None:
        return out
    d = t.a+t.b
    left = local_greedy(t.left, outside_count+2, outside_length+d)
    right = local_greedy(t.right, outside_count+2, outside_length+d)
    def block(count, length):
        return (F(count)/length)**count if count else F(1)
    def score(s):
        k = 2*s.count
        return block(outside_count+k, outside_length+s.length) * block(2*t.internal-k, t.total-s.length)
    for x in left.values():
        for y in right.values():
            k = 1+x.count+y.count
            s = State(k, x.length+y.length+d, t, x, y)
            if k not in out or score(s) > score(out[k]):
                out[k] = s
    return out


def main():
    count = 0
    for n in range(1, 6):
        for shape in shapes(n):
            for lengths in product((1, 3), repeat=2*n-2):
                check_tree(instantiate(shape, lengths))
                count += 1
    witness = parse_newick('(((a:5,b:3):5,(c:1,d:1):2):1,(e:20,f:2):1);')
    check_tree(witness)
    exact = solve(witness)
    greedy = max(local_greedy(witness).values(), key=lambda s:profile(witness,s))
    ratio = profile(witness,exact) / profile(witness,greedy)
    assert (2*exact.count, exact.length) == (6, F(11))
    assert (2*greedy.count, greedy.length) == (8, F(19))
    assert ratio == F(152852067369,149923840000) > 1
    quoted = parse_newick("('a b':0.1,'c''d':2e-1)root:9;")
    assert quoted.labels() == ['a b', "c'd"] and quoted.total == F(3,10)
    for text in ('(a:0,b:1);','(a:1,b:2,c:3);','(a,b:1);','(a:1,a:2);'):
        try:
            parse_newick(text)
            raise AssertionError('Invalid input accepted: '+text)
        except ValueError:
            pass
    result = {'exhaustively_checked_positive_length_trees':count,
        'leaf_range':[1,5], 'branch_lengths':[1,3],
        'checks':['all countwise extrema','unrestricted profile optimum',
            'ordered profile optimum','every feasible species-count restriction','quadratic pair budget'],
        'greedy_counterexample':{'newick':'(((a:5,b:3):5,(c:1,d:1):2):1,(e:20,f:2):1);',
            'exact':[6,11], 'greedy':[8,19], 'profile_ratio':str(ratio)},
        'lean_compiled':False}
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
