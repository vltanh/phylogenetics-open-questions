"""Rational NeighborNet fitting for a fixed order, with a checked optimality gap."""

from fractions import Fraction as Q
from itertools import combinations
from weighting import _check, certificate, inverse_product, pairs


def gram(n):
    """Sparse rows of B B^T via the second compound of C C^T."""
    if n < 2:
        raise ValueError("at least two taxa required")
    ids = pairs(n)
    index = {p: i for i, p in enumerate(ids)}
    rows = [{i: 2} for i in range(n)]
    for i in range(n):
        j = (i + 1) % n
        sign = 1 if j == 0 else -1
        rows[i][j] = rows[i].get(j, 0) + sign
        rows[j][i] = rows[j].get(i, 0) + sign
    result = []
    for i, j in ids:
        h = {}
        for p, a in rows[i].items():
            for q, b in rows[j].items():
                if p == q:
                    continue
                k = index[(p, q) if p < q else (q, p)]
                h[k] = h.get(k, 0) + (a*b if p < q else -a*b)
        result.append({k: Q(t, 4) for k, t in h.items() if t})
    return result


def _components(h, remaining):
    seen = set()
    for start in remaining:
        if start in seen:
            continue
        seen.add(start)
        component = [start]
        for i in component:
            for j in h[i]:
                if j in remaining and j not in seen:
                    seen.add(j)
                    component.append(j)
        yield component


def _eliminate(rows, count):
    """Reduce the leading principal block of the augmented system to identity."""
    for i in range(count):
        pivot = rows[i][i]
        if pivot <= 0:
            raise ArithmeticError("expected a positive definite principal block")
        rows[i] = [x/pivot for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[i]:
                rows[j] = [a-row[i]*b for a, b in zip(row, rows[i])]


def _complement(rows):
    """Solve the reduced problem with rows [S | r] and slack Sx - r."""
    u = len(rows)
    for size in range(u + 1):
        for face in combinations(range(u), size):
            trial = [[rows[i][j] for j in face] + [rows[i][-1]] for i in face]
            _eliminate(trial, size)
            x = [Q(0)]*u
            for i, row in zip(face, trial):
                x[i] = row[-1]
            if min(x, default=0) < 0:
                continue
            if all(sum(a*t for a, t in zip(row[:-1], x)) >= row[-1] for row in rows):
                return x
    raise ArithmeticError("no complementary face")


def _block(component, forced, h, b):
    fixed = [i for i in component if i in forced]
    free = [i for i in component if i not in forced]
    order = fixed + free
    rows = [[h[i].get(j, Q(0)) for j in order] + [-b[i]] for i in order]
    f = len(fixed)
    _eliminate(rows, f)
    x = _complement([row[f:] for row in rows[f:]])
    y = [row[-1] - sum(a*t for a, t in zip(row[f:-1], x)) for row in rows[:f]]
    return dict(zip(order, y + x)), len(free)


def fit(n, distances, proposal=None):
    """Return the unique optimum and its gradient in lexicographic pair order.

    Inputs are rational. A supplied proposal must be nonnegative. The face
    search can be exponential in the largest unresolved component.
    """
    d = _check(n, distances)
    b = inverse_product(n, d)
    w = [max(t, Q(0)) for t in b] if proposal is None else _check(n, proposal)
    info = certificate(n, d, w)
    gap = info["gap"]
    h = gram(n)
    zero = set(info["screened_zero_splits"])
    forced = {i for i, p in enumerate(pairs(n)) if p in zero}
    remaining = {i for i, t in enumerate(w) if t*t <= 2*gap*h[i][i]}
    if not forced <= remaining:
        raise ArithmeticError("incompatible screens")
    dual = [Q(0)]*len(d)
    blocks = []
    for component in _components(h, remaining):
        values, u = _block(component, forced, h, b)
        blocks.append((len(component), u))
        for i, t in values.items():
            dual[i] = t
    z = [v + sum(a*dual[j] for j, a in row.items()) for row, v in zip(h, b)]
    final = certificate(n, d, z)
    if final["gap"] or final["dual_gradient"] != dual:
        raise ArithmeticError("fit failed its optimality check")
    return {"weights": z, "gradient": dual, "objective": final["objective"],
            "gap": final["gap"], "proposal_gap": gap, "blocks": blocks,
            "positive": set(range(len(d))) - remaining, "zero": forced}
