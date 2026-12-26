"""Identify the hybrid, root side and directed paths using triples of gene distances."""

from itertools import combinations
from math import expm1, isfinite
from cutoff import all_pairs, pair


def evidence(labels, observations, scale=1):
    """Return the empirical cherry and score rows for every unordered triple.

    Each position denotes the omitted member of the closest pair. Inputs are
    maps keyed by unordered pairs. Scaling is fixed before sampling. Ties at
    the minimum contribute zero to both rows and count against the error budget.
    """
    labels = tuple(labels)
    if len(labels) < 3 or len(set(labels)) != len(labels):
        raise ValueError("need distinct labels for triples")
    if not isfinite(scale) or scale <= 0:
        raise ValueError("need a positive finite score scale")
    keys = all_pairs(labels)
    rows = {xyz: ([0] * 3, [0.0] * 3) for xyz in combinations(labels, 3)}
    edges = [(pair(y, z), pair(x, z), pair(x, y), p, w)
             for (x, y, z), (p, w) in rows.items()]
    n = 0
    for sample in observations:
        if sample.keys() != keys or not all(isfinite(t) and t >= 0 for t in sample.values()):
            raise ValueError("need nonnegative finite distances for every pair")
        n += 1
        for yz, xz, xy, p, w in edges:
            values = (sample[yz], sample[xz], sample[xy])
            m = min(values)
            if values.count(m) != 1:
                continue
            i = values.index(m)
            p[i] += 1
            w[i] += -expm1(-max(values) / scale)
    if not n:
        raise ValueError("need at least one locus")
    for p, w in rows.values():
        for i in range(3):
            p[i] /= n
            w[i] /= n
    return rows


def scan(labels, moments, eta):
    """Return candidate hybrids, omitted labels and all older/younger relations.

    An empty set of hybrids means abstention. Incompatible reports are retained.
    Omitted labels have the root-side interpretation only for a complete scan
    under the model and separation conditions in the paper.
    """
    labels = tuple(labels)
    if len(labels) < 3 or len(set(labels)) != len(labels):
        raise ValueError("need distinct labels for triples")
    if not isfinite(eta) or eta < 0:
        raise ValueError("need finite nonnegative error tolerance")
    if set(combinations(labels, 3)) != moments.keys():
        raise ValueError("need all triples in the supplied label order")
    omitted = set(labels)
    suggested = set()
    older = set()
    for xyz, (p, w) in moments.items():
        if len(p) != 3 or len(w) != 3 or not all(0 <= x <= 1 for x in (*p, *w)):
            raise ValueError("invalid moment row")
        k = min(range(3), key=p.__getitem__)
        i, j = (1 if k != 1 else 0), (2 if k != 2 else 0)
        if min(p[i], p[j]) <= p[k] + 2*eta:
            continue
        omitted.difference_update(xyz)
        D = (w[i]-w[k])*(p[j]-p[k]) - (w[j]-w[k])*(p[i]-p[k])
        if D > 8*eta:
            suggested.add(xyz[i])
            older.add((xyz[j], xyz[k]))
        elif D < -8*eta:
            suggested.add(xyz[j])
            older.add((xyz[i], xyz[k]))
        else:
            suggested.add(xyz[k])
    return suggested, omitted, older


def paths(labels, result):
    """Return the ordinary vertices along both paths, or None for inconsistent data.

    For a cycle below a known root component, exclude that component from labels
    and input observations before running the scan.
    """
    proposed, omitted, older = result
    if len(proposed) != 1 or len(omitted) > 1 or not proposed.isdisjoint(omitted):
        return None
    vertices = set(labels) - proposed - omitted
    if len(vertices) < 2:
        return None
    x = next(v for v in labels if v in vertices)
    side = {v for v in vertices if v == x or (x, v) in older or (v, x) in older}
    order = {v: 0 for v in vertices}
    for u, v in older:
        if u not in vertices or v not in vertices:
            return None
        order[v] += 1
    answer = tuple(sorted(s, key=order.get) for s in (side, vertices - side))
    return answer if older == {p for s in answer for p in combinations(s, 2)} else None
