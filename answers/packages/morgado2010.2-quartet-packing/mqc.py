"""Exact maximum quartet consistency with Z3 Optimize."""
import itertools as it
import time
from collections import Counter
import z3

METHODS = ("rank", "rank-pack", "anchor", "anchor-pack")


def topologies(scope):
    a, b, c, d = scope
    return [(a, b, c, d), (a, c, b, d), (a, d, b, c)]


def reports(n, digits):
    scopes = list(it.combinations(range(n), 4))
    if n < 4 or len(digits) != len(scopes) or set(digits) - set("012"):
        raise ValueError("Expected a resolution digit for each sorted quartet")
    return [topologies(s)[int(i)] for s, i in zip(scopes, digits)]


def cores(q, n):
    """Saturation ab|cd implies ab|cx or ax|cd."""
    indexes = {tuple(sorted(t)): i for i, t in enumerate(q)}
    out = set()

    def misses(i, a, b):
        u, v, w, x = q[i]
        return (a in (u, v)) != (b in (u, v))

    for i, (a, b, c, d) in enumerate(q):
        for x in range(n):
            if x in q[i]:
                continue
            for u in (a, b):
                j = indexes[tuple(sorted((u, c, d, x)))]
                if misses(j, c, d):
                    for w in (c, d):
                        k = indexes[tuple(sorted((a, b, w, x)))]
                        if misses(k, a, b):
                            out.add(tuple(sorted((i, j, k))))
    return sorted(out)


def packing(conflicts):
    degree = Counter(i for c in conflicts for i in c)

    def priority(c):
        a, b, d = sorted(degree[i] for i in c)
        return (a + b - d, a + b, c)

    taken = set()
    for c in sorted(conflicts, key=priority):
        if taken.isdisjoint(c):
            taken.update(c)
            yield c


def rank(n, q, emit):
    def m(i, j):
        return f"m{min(i,j)}_{max(i,j)}"

    for i, j in it.combinations(range(n), 2):
        x = m(i, j)
        emit(f"(declare-const {x} Int)(assert (and (>= {x} 1) (<= {x} {(n+1)//2})))")
    for i, j, k in it.combinations(range(n), 3):
        x, y, z = m(i, j), m(i, k), m(j, k)
        emit(f"(assert (or (and (= {x} {y}) (> {y} {z})) "
             f"(and (= {x} {z}) (> {z} {y})) (and (= {y} {z}) (> {z} {x}))))")
    for i, (a, b, c, d) in enumerate(q):
        x, y, z, w = m(a, c), m(b, d), m(a, b), m(c, d)
        emit(f"(declare-const q{i} Int)(assert (ite "
             f"(or (and (> {x} {z}) (> {y} {z})) (and (> {x} {w}) (> {y} {w}))) "
             f"(= q{i} 1) (= q{i} 0)))")
    return [f"(= q{i} 1)" for i in range(len(q))]


def anchor(n, q, emit):
    def t(a, b, c):
        return f"t{min(a,b)}_{max(a,b)}_{c}"

    for i, j, k in it.combinations(range(1, n), 3):
        x, y, z = t(i, j, k), t(i, k, j), t(j, k, i)
        for v in (x, y, z):
            emit(f"(declare-const {v} Bool)")
        emit(f"(assert (or {x} {y} {z}))(assert (or (not {x}) (not {y})))"
             f"(assert (or (not {x}) (not {z})))(assert (or (not {y}) (not {z})))")
    for a, b, c, d in it.permutations(range(1, n), 4):
        emit(f"(assert (or (not {t(a,b,c)}) {t(a,d,c)} {t(a,b,d)}))")
    for i, (a, b, c, d) in enumerate(q):
        test = (t(c, d, b) if a == 0 else
                f"(or (and {t(a,b,c)} {t(a,b,d)}) (and {t(c,d,a)} {t(c,d,b)}))")
        emit(f"(declare-const q{i} Bool)(assert (= q{i} {test}))")
    return [f"q{i}" for i in range(len(q))]


def solve(n, digits, method, seconds):
    if method not in METHODS:
        raise ValueError(method)
    start = time.perf_counter()
    q = reports(n, digits)
    lines = []
    uses_rank = method.startswith("rank")
    hits = (rank if uses_rank else anchor)(n, q, lines.append)
    conflicts = cores(q, n) if method.endswith("pack") else []
    blocks = list(packing(conflicts))
    used = {i for block in blocks for i in block}
    for i, j, k in conflicts:
        lines.append(f"(assert (not (and {hits[i]} {hits[j]} {hits[k]})))")
    soft = [h for i, h in enumerate(hits) if i not in used]
    for i, j, k in blocks:
        x, y, z = hits[i], hits[j], hits[k]
        soft.extend([f"(or {x} {y} {z})",
                     f"(or (and {x} {y}) (and {y} {z}) (and {x} {z}))"])
    for i, expr in enumerate(soft):
        lines.append(f"(declare-const s{i} Bool)(assert (= s{i} {expr}))")
    opt = z3.Optimize()
    opt.from_string("\n".join(lines))
    for i in range(len(soft)):
        cost = opt.add_soft(z3.Bool(f"s{i}"), 1)
    build = time.perf_counter() - start
    row = dict(build=round(build, 6), offset=len(blocks), status="timeout")
    remaining = int(1000 * (seconds - build))
    if remaining > 0:
        opt.set(timeout=remaining)
        result = opt.check()
        if result == z3.sat and cost.lower().eq(cost.upper()):
            model = opt.model()
            lost = len(blocks) + cost.lower().as_long()
            actual = [(model.eval(z3.Int(f"q{i}")).as_long() if uses_rank
                       else int(z3.is_true(model.eval(z3.Bool(f"q{i}")))))
                      for i in range(len(q))]
            if len(q) - sum(actual) != lost:
                raise ArithmeticError("Objective disagrees with indicators")
            if uses_rank:
                witness = [model.eval(z3.Int(f"m{i}_{j}")).as_long()
                           for i, j in it.combinations(range(n), 2)]
            else:
                witness = [next(u for u, (a, b, c) in enumerate(
                    ((i, j, k), (i, k, j), (j, k, i)))
                    if z3.is_true(model.eval(z3.Bool(f"t{a}_{b}_{c}"))))
                    for i, j, k in it.combinations(range(1, n), 3)]
            if time.perf_counter() - start <= seconds:
                row.update(status="optimal", loss=lost, witness=witness)
        elif result != z3.unknown:
            raise ArithmeticError("No certified optimum", result)
        elif opt.reason_unknown() not in ("unknown", "timeout", "canceled", "sat.canceled"):
            raise ArithmeticError(opt.reason_unknown())
    row.update(seconds=round(time.perf_counter() - start, 6))
    return row
