"""Exact grid certificates for joint quartet fit up to a hybridization cap."""

from fractions import Fraction as Q
from itertools import product

from genes import Compiler, binary_networks
from tape import Tape
from network_fit import as_text, likelihood, rational, ray_envelope, universal, validate_counts


def rootings(j):
    """All root positions for the unrooted quartet pairing 0 with j+1."""
    a, b = 0, j + 1
    c, d = (i for i in range(1, 4) if i != b)
    return (((a, b), (c, d)), (a, (b, (c, d))), (b, (a, (c, d))),
            (c, (d, (a, b))), (d, (c, (a, b))))


def compile_rows(net, rows):
    tape = Tape()
    compiler = Compiler(tape)
    outputs = []
    for tips, _, _ in rows:
        outputs.append(tuple(tape.sum(compiler.locus(net, tips, [tree])
                                      for tree in rootings(j)) for j in range(3)))
    return tape, outputs


def fit_point(tape, outputs, rows, x):
    values = tape.forward(x)
    score = Q(0)
    for indices, (_, counts, weight) in zip(outputs, rows, strict=True):
        p = tuple(values[i] for i in indices)
        if sum(p) != 1 or min(p) <= 0:
            raise ArithmeticError("CFs must be positive and normalized")
        score += weight * universal(counts) / likelihood(counts, p)
    return score


def tree_major(net, tips):
    """The major pair is the two-leaf trace of any separating tree edge."""
    masks = [set() for _ in range(len(net.rows)+1)]
    for i, t in enumerate(tips):
        masks[t].add(i)
    for v, node in enumerate(net.rows):
        if node.second is not None:
            raise ValueError("tree expected")
        if len(masks[v]) == 2:
            side = masks[v] if 0 in masks[v] else set(range(4)) - masks[v]
            return max(side)-1
        masks[node.first.parent].update(masks[v])
    raise ValueError("unresolved quartet")


def fit_network(net, rows, k):
    tape, outputs = compile_rows(net, rows)
    names = sorted(tape.names)
    coords = tuple(Q(j+1, k+2) for j in range(k+1))
    best = min(fit_point(tape, outputs, rows, dict(zip(names, p)))
               for p in product(coords, repeat=len(names)))
    return best


def evaluate(payload):
    """Enumerate the entire family, allowing repeated orders of one topology."""
    n, h, k = (payload[key] for key in ("taxa", "cap", "grid"))
    if any(type(v) is not int for v in (n,h,k)) or n < 4 or min(h,k) < 0:
        raise ValueError("taxa, cap and grid must be integers with taxa >= 4 and cap, grid >= 0")
    alpha = rational(payload.get("alpha", "1/20"))
    if not 0 < alpha < 1 or not payload["rows"]:
        raise ValueError("expected alpha in (0, 1) and nonempty rows")
    rows = []
    for row in payload["rows"]:
        tips = tuple(row["tips"])
        if (len(tips) != 4 or any(type(x) is not int or not 0 <= x < n for x in tips)
                or len(set(tips)) != 4):
            raise ValueError("each quartet requires distinct labels in range(taxa)")
        counts = validate_counts(row["counts"])
        w = rational(row.get("weight", Q(1, len(payload["rows"]))))
        rows.append((tips, counts, w))
    if min(w for _, _, w in rows) < 0 or sum(w for _, _, w in rows) != 1:
        raise ValueError("nonnegative row weights must sum to one")
    upper = None
    tree_lower = None
    for r in range(h+1):
        for net in binary_networks(n, r):
            g = fit_network(net, rows, k)
            upper = g if upper is None else min(upper, g)
            if h == 0:
                c = sum(w * universal(y) / ray_envelope(y, tree_major(net, t))[0]
                        for t, y, w in rows)
                tree_lower = c if tree_lower is None else min(tree_lower, c)
    if upper is None:
        raise ArithmeticError("empty candidate family")
    degree = 10 * (2*n + 2*h - 2) * max(sum(y) for _, y, _ in rows)
    factor = Q(k+1, k+2)**degree
    lower = factor * upper
    out = {"mode": "network_grid", "cap": h, "grid": k, "budget": degree,
           "grid_lower": as_text(lower), "upper": as_text(upper), "threshold": as_text(1/alpha)}
    if tree_lower is not None:
        out["tree_topology_lower"] = as_text(tree_lower)
        lower = max(lower, tree_lower)
    if lower > upper:
        raise ArithmeticError("invalid bracket")
    out.update(lower=as_text(lower), reject=lower >= 1/alpha,
               decision=("reject" if lower >= 1/alpha else
                         "below_threshold" if upper < 1/alpha else "unresolved"),
               fixed_horizon_only=True)
    return out
