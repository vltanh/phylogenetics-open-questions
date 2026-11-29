#!/usr/bin/env python3
"""Independent exact-rational checks, not Lean elaboration or a uniform proof.

Compute the actual Markov sum and Sankoff minimum on all ordered shapes with
at most five total leaves (including the observed root). Check every box corner
at four caps. Larger random trees use interior as well as endpoint parameters.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import random


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((l, r) for k in range(1, n)
                 for l in shapes(k) for r in shapes(n-k))


def label(shape, states):
    if shape is None:
        return next(states)
    return (label(shape[0], states), label(shape[1], states))


def score(t, parent):
    if isinstance(t, int):
        return int(t != parent)
    return min(score(t[0], b)+score(t[1], b)+int(b != parent)
               for b in (0, 1))


def fitch(t):
    if isinstance(t, int):
        return 0, frozenset([t])
    k, a = fitch(t[0])
    h, b = fitch(t[1])
    common = a & b
    return (k+h, common) if common else (k+h+1, a | b)


def mix(p, a, b):
    return ((1-p)*a+p*b, p*a+(1-p)*b)


def corner_messages(t, u):
    if isinstance(t, int):
        return [((1-p, p) if t == 0 else (p, 1-p)) for p in (Q(0), u)]
    left, right = corner_messages(t[0], u), corner_messages(t[1], u)
    return [mix(p, a*x, b*y) for (a,b), (x,y), p in
            product(left, right, (Q(0), u))]


def region_holds(t, v, u):
    k, tag = fitch(t)
    x, y = (v[0]/u**k, v[1]/u**k)
    assert x >= 0 and y >= 0
    if tag == frozenset([0]):
        assert x+y <= 1 and y <= u
    elif tag == frozenset([1]):
        assert x+y <= 1 and x <= u
    else:
        assert x <= 1 and y <= 1 and x+y <= 2*(1-u)


def random_tree(n, rng):
    if n == 1:
        return rng.randrange(2)
    k = rng.randrange(1, n)
    return (random_tree(k, rng), random_tree(n-k, rng))


def random_message(t, u, rng):
    p = u*Q(rng.randrange(11), 10)
    if isinstance(t, int):
        out = (1-p, p) if t == 0 else (p, 1-p)
    else:
        a,b = random_message(t[0], u, rng)
        x,y = random_message(t[1], u, rng)
        out = mix(p, a*x, b*y)
    region_holds(t, out, u)
    return out


def witness(t, parent, u):
    if isinstance(t, int):
        p = Q(0) if t == parent else u
        return (1-p, p) if t == 0 else (p, 1-p)
    b = min((0,1), key=lambda c: score(t[0],c)+score(t[1],c)+int(c != parent))
    a,h = witness(t[0], b, u)
    x,y = witness(t[1], b, u)
    return mix(Q(0) if b == parent else u, a*x, h*y)


def main():
    caps = [Q(3,10), Q(1,3), Q(2,5), Q(1,2)]
    trees = corners = comparisons = 0
    for n in range(1,5):
        for shape in shapes(n):
            for states in product((0,1), repeat=n):
                t = label(shape, iter(states))
                k, tag = fitch(t)
                for s in (0,1):
                    assert score(t,s) == k+int(s not in tag)
                trees += 1
                for u in caps:
                    messages = corner_messages(t,u)
                    corners += len(messages)
                    for v in messages:
                        region_holds(t,v,u)
                    for s in (0,1):
                        exact = u**score(t,s)
                        assert max(v[s] for v in messages) == exact
                        assert witness(t,s,u)[s] == exact
                        comparisons += 1
    rng = random.Random(20261129)
    random_cases = 500
    for _ in range(random_cases):
        t = random_tree(rng.randrange(2,21),rng)
        u = rng.choice(caps)
        v = random_message(t,u,rng)
        for s in (0,1):
            assert v[s] <= u**score(t,s)
            assert witness(t,s,u)[s] == u**score(t,s)
    # The bound actually fails below the claimed threshold, even at five taxa.
    low = Q(1,4)
    t = (0, ((0,1),1))
    low_max = max(v[0] for v in corner_messages(t,low))
    assert low_max > low**score(t,0)
    result = {
        'check_kind': 'exact rational finite checks; not a uniform proof or Lean compilation',
        'caps': list(map(str,caps)),
        'ordered_shapes_and_state_patterns': trees,
        'corner_messages_checked': corners,
        'rooted_site_maximum_comparisons': comparisons,
        'random_interior_and_witness_cases': random_cases,
        'largest_random_total_leaf_count': 21,
        'below_threshold_countercheck': {
            'u': str(low), 'conditional_maximum': str(low_max),
            'u_to_parsimony': str(low**score(t,0)),
        },
        'lean_compiled': False,
    }
    (Path(__file__).parent/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
