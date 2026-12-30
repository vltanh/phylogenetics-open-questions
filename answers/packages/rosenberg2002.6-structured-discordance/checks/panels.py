"""Exact exchange panels. Pattern masks contain the slots without exchange."""
from collections import defaultdict
from fractions import Fraction as F
from math import prod

from discordance import probability, rational


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            break
        sub = (sub - 1) & mask


def validate(survival, f):
    x = tuple(tuple(map(probability, row)) for row in survival)
    f = tuple(map(probability, f))
    if len(f) != 2**len(x) or len(set(map(len, x))) > 1 or any(0 in row for row in x):
        raise ValueError("expected positive survivals and a complete pattern table")
    return x, f


def contrast(f, mask):
    return sum((-1)**(mask ^ sub).bit_count()*f[sub] for sub in subsets(mask))


def panel(survival, f, n):
    """Average the pattern table with independent exchange indicators."""
    x, f = validate(survival, f)
    n = tuple(n)
    if any(not isinstance(j, int) or j < 0 for j in n) or (x and len(x[0]) != len(n)):
        raise ValueError("invalid integer exposure")
    z = [prod(t**k for t, k in zip(row, n)) for row in x]
    return sum(v * prod(r if mask & (1 << i) else 1-r for i, r in enumerate(z))
               for mask, v in enumerate(f))


def spectrum(survival, f, dimensions):
    """Return nonzero signed weights after grouping equal product nodes."""
    x, f = validate(survival, f)
    if not isinstance(dimensions, int) or dimensions < 0 or (x and len(x[0]) != dimensions):
        raise ValueError("invalid exposure dimension")
    weights = defaultdict(F)
    for mask in range(len(f)):
        node = tuple(prod(row[j] for i, row in enumerate(x) if mask & (1 << i))
                     for j in range(dimensions))
        weights[node] += contrast(f, mask)
    return {k: v for k, v in weights.items() if v}


def diagonal(z):
    return tuple(tuple(value if i == j else F(1) for j in range(len(z)))
                 for i, value in enumerate(z))


def adaptive(d, query):
    """Recover active survivals and the table given positive diagonal costs."""
    masks = range(1 << d)
    cube = [probability(query(tuple(mask >> i & 1 for i in range(d)))) for mask in masks]
    survival = []
    for i in range(d):
        bit = 1 << i
        m = next((k for k in masks if not k & bit and cube[k] != cube[k | bit]), None)
        if m is None:
            survival.append(None)
            continue
        third = probability(query(tuple(2 if j == i else m >> j & 1 for j in range(d))))
        z = (third - cube[m | bit]) / (cube[m | bit] - cube[m])
        if not 0 < z < 1:
            raise ValueError("invalid positive-cost edge ratio")
        survival.append(z)
    # For an inactive slot every affected contrast vanishes.
    coeff = []
    for mask in masks:
        scale = prod(1-z for i, z in enumerate(survival) if mask & (1 << i) and z is not None)
        coeff.append(contrast(cube, mask)/scale)
    table = tuple(probability(sum(coeff[k] for k in subsets(mask ^ ((1 << d) - 1))))
                  for mask in masks)
    return tuple(survival), table


def scalar_alias(left, right):
    """Construct the interior binary witness for the consecutive scalar design."""
    def products(row):
        z = tuple(map(probability, row))
        if 0 in z:
            raise ValueError("survival must be positive")
        out = {}
        for mask in range(1 << len(z)):
            out.setdefault(prod(u for i, u in enumerate(z) if mask & (1 << i)), []).append(mask)
        return out

    x, y = products(left), products(right)
    nodes = x.keys() | y.keys()
    weights = {u: F(1)/prod(u-v for v in nodes if u != v) for u in nodes}

    def lift(rows, sign):
        coeff = {}
        for u, masks in rows.items():
            w = weights[u] if sign > 0 else (0 if u in x else -weights[u])
            coeff.update((k, rational(w)/len(masks)) for k in masks)
        return [sum(coeff[j] for j in subsets(mask)) for mask in range(len(coeff))]

    f, g = lift(x, 1), lift(y, -1)
    scale = 2*(1 + sum(map(abs, f+g)))
    return tuple(F(1, 2) + v/scale for v in f), tuple(F(1, 2) + v/scale for v in g), len(nodes)
