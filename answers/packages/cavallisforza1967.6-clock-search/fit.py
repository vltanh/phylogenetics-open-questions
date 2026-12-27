"""Exact critical-value search for rooted ML or Brownian contrasts."""
from functools import lru_cache
from itertools import combinations
import sympy as sp
import z3


CLOCK = "root"
REML = "clock-contrast"
FREE = "free-contrast"


@lru_cache(None)
def binary(labels):
    """Each family includes its top and every singleton."""
    if len(labels) == 1:
        return (frozenset([labels]),)
    out = []
    for size in range(1, len(labels)):
        for side in combinations(labels[1:], size):
            other = tuple(i for i in labels if i not in side)
            for a in binary(side):
                for b in binary(other):
                    out.append(a | b | {labels})
    return tuple(out)


def faces(n, mode):
    """Positive clades encode free splits or internal clock heights."""
    used = set()
    free = mode == FREE
    labels = tuple(range(int(free), n))
    for hierarchy in binary(labels):
        pool = sorted(x for x in hierarchy if free or (1 < len(x) < n))
        for k in range(int(free), len(pool)+1):
            for selected in combinations(pool, k):
                face = selected if free else (labels,) + selected
                if face in used:
                    continue
                used.add(face)
                if free:
                    signatures = {tuple(i in c for c in face) for i in range(n)}
                    if len(signatures) != n:
                        continue
                yield face


def data_matrix(data):
    x = sp.Matrix([[sp.Rational(t) for t in row] for row in data])
    if x.rows < 2 or x.cols < 1:
        raise ValueError("Supply at least two rows and one character")
    return x


def gram(x):
    z = x[1:, :] - sp.ones(x.rows-1, 1) * x[0, :]
    return z * z.T


def model(n, s, mode, face):
    t = sp.symbols(f"t0:{len(face)}")
    parents = []
    if mode == FREE:
        a = sp.zeros(n-1)
        for h, c in zip(t, face):
            v = sp.Matrix([int(i in c) for i in range(1, n)])
            a += h * v * v.T
    else:
        for i, c in enumerate(face[1:], 1):
            j = min((j for j, b in enumerate(face) if set(c) < set(b)),
                    key=lambda j: len(face[j]))
            parents.append((i,j))

        def entry(i, j):
            if i == j:
                return t[0]
            k = min((k for k, c in enumerate(face) if i in c and j in c),
                    key=lambda k: len(face[k]))
            return t[0] - t[k]

        c = sp.Matrix(n, n, entry)
        b = (-sp.ones(n-1,1)).row_join(sp.eye(n-1))
        a = b * c * b.T
    m = sp.expand(a.det(method="berkowitz"))
    num = sp.expand((a.adjugate(method="berkowitz") * s).trace())
    det = sp.expand(c.det(method="berkowitz")) if mode == CLOCK else m
    return t, parents, m, num, det


def convert(f, t, v):
    """Translate a rational polynomial into ordered-ring operations."""
    total = z3.RealVal(0)
    for powers, coeff in sp.Poly(f, *t).terms():
        term = z3.RealVal(str(coeff))
        for x, degree in zip(v, powers):
            for _ in range(degree):
                term *= x
        total += term
    return z3.simplify(total)


def critical(n, p, s, mode, face):
    t, parents, m, num, det = model(n, s, mode, face)
    d = n if mode == CLOCK else n-1
    pos = [z3.Real(str(x)) for x in t]
    eq = [x > 0 for x in pos] + [pos[i] < pos[j] for i,j in parents]
    z = lambda f: convert(f, t, pos)
    score = z(det)
    eq += [score > 0, z(m) > 0, z(num - p*d*m) == 0]
    for x in t:
        a, b, c = (sp.diff(f, x) for f in (det, m, num))
        if mode == CLOCK:
            eq.append(score*z(c-p*d*b) + p*z(m)*z(a) == 0)
        else:
            eq.append(z(c-p*(d-1)*b) == 0)
    if mode == FREE and n <= 4:
        inv = sp.Symbol("inv")
        equations = [num-p*d*m, 1-inv*m]
        equations.extend(sp.diff(num-p*(d-1)*m, x) for x in t)
        basis = sp.groebner(equations, inv, *t, order="grevlex")
        aux = z3.Real("inv")
        eq.extend(convert(f, (inv,*t), [aux,*pos]) == 0 for f in basis)
    return pos, score, eq


def find(eq):
    solver = z3.SolverFor("QF_NRA")
    solver.add(*eq)
    status = solver.check()
    if status == z3.unknown:
        raise ArithmeticError(solver.reason_unknown())
    return solver.model() if status == z3.sat else None


def image(poly, a, b, g):
    """Isolate g(u) without arithmetic on separate copies of an algebraic root."""
    x, = poly.gens
    coefficients = sp.Poly(g, x, domain=sp.QQ).all_coeffs()
    if a == b or len(coefficients) == 1:
        return z3.RealVal(str(g.subs(x, a)))
    t = sp.Symbol("w")
    res = sp.Poly(sp.resultant(poly.as_expr(), t-g, x), t).sqf_part()
    while True:
        l = r = coefficients[0]
        for c in coefficients[1:]:
            products = (a*l, b*l, a*r, b*r)
            l, r = c + min(products), c + max(products)
        if res.count_roots(l, r) == 1:
            w = z3.Real("w")
            model = find([convert(res.as_expr(), (t,), [w]) == 0,
                          w >= z3.RealVal(str(l)), w <= z3.RealVal(str(r))])
            if model is None:
                raise ArithmeticError("Image isolation failed")
            return model[w]
        a, b = poly.refine_root(a, b, steps=8)


def section(n, p, s, mode, face):
    """Exact projection on small clock faces. Fall back for higher-dimensional fibres."""
    t, parents, m, num, det = model(n, s, mode, face)
    d = n if mode == CLOCK else n-1
    m, num, det = [f.subs(t[0], 1) for f in (m, num, det)]
    eq = []
    for x in t[1:]:
        f = sp.diff(det,x)*num*m + d*det*(m*sp.diff(num,x) - num*sp.diff(m,x))
        f = sp.expand(f)
        if f == 0:
            return None
        eq.append(sp.cancel(f/sp.gcd(f, (m*num*det)**2)))
    if not eq:
        scale = sp.cancel(num/(p*d*m))
        return [(z3.RealVal(str(det*scale**d)), (z3.RealVal(str(scale)),))]
    y = t[-1]
    eliminant = eq[0] if len(eq) == 1 else sp.resultant(*eq, t[1])
    if eliminant == 0:
        return None
    candidates = []
    for poly, _ in sp.Poly(eliminant, y, domain=sp.QQ).factor_list()[1]:
        if poly.eval(0)*poly.eval(1) == 0 or not poly.count_roots(0,1):
            continue
        f = poly.as_expr()

        def reduce_mod(u):
            return sp.rem(u, f, y, domain=sp.QQ)

        ages = [sp.S.One, y]
        if len(eq) == 2:
            x = t[1]
            basis = sp.groebner([f, *eq], x, y, domain=sp.QQ, order="lex")
            if basis[0] == 1:
                continue
            rule = next((g for g in basis if sp.degree(g, x) == 1), None)
            if rule is None and poly.degree() == 1:
                for g in basis:
                    h = g.subs(y, -poly.nth(0)/poly.nth(1))
                    if h != 0 and sp.degree(h, x) > 0:
                        linear = sp.sqf_part(h, x)
                        if sp.degree(linear, x) == 1:
                            rule = linear
                            break
            if rule is None:
                return None
            inv = sp.invert(rule.coeff(x), f, y, domain=sp.QQ)
            ages.insert(1, reduce_mod(-rule.subs(x, 0)*inv))
        sub = dict(zip(t[1:], ages[1:]))
        if any(reduce_mod(g.subs(sub)) != 0 for g in eq):
            continue
        a, b, c = (reduce_mod(g.subs(sub)) for g in (m,num,det))
        if a == 0:
            continue
        scale = reduce_mod(b * sp.invert(p*d*a, f, y, domain=sp.QQ))
        value = reduce_mod(c*scale**d)
        var = z3.Real("u")
        z = lambda g: convert(g, (y,), [var])
        cond = [z(f) == 0, z(a) > 0, z(b) > 0, z(c) > 0]
        cond.extend(z(h) > 0 for h in ages)
        cond.extend(z(ages[i]) < z(ages[j]) for i,j in parents)
        for (lo, hi), _ in poly.intervals(inf=0, sup=1):
            left, right = z3.RealVal(str(lo)), z3.RealVal(str(hi))
            box = var == left if lo == hi else z3.And(left < var, var < right)
            sol = find([*cond, box])
            if sol is not None:
                eval_at = lambda g: image(poly, lo, hi, g)
                candidates.append((eval_at(value), tuple(eval_at(reduce_mod(h*scale))
                                                         for h in ages)))
    return candidates


def candidates_for(x, s, mode, face):
    if len(face) <= 3 and mode != FREE:
        points = section(x.rows, x.cols, s, mode, face)
        if points is not None:
            yield from points
            return
    v, score, eq = critical(x.rows, x.cols, s, mode, face)
    local = None
    while True:
        w = find(eq if local is None else [*eq, score < local])
        if w is None:
            return
        candidate = z3.simplify(w.eval(score))
        if local is not None and not z3.is_true(z3.simplify(candidate < local)):
            raise ArithmeticError("No strict improvement")
        local = candidate
        yield candidate, tuple(z3.simplify(w.eval(t)) for t in v)


def truth(predicate):
    value = z3.simplify(predicate)
    if not (z3.is_true(value) or z3.is_false(value)):
        raise ArithmeticError("Undecided comparison")
    return z3.is_true(value)


def exact(data, mode=CLOCK):
    """Return determinant at fitted scale and a witness for every winning face."""
    if mode not in (CLOCK, REML, FREE):
        raise ValueError(mode)
    x = data_matrix(data)
    if len({tuple(x.row(i)) for i in range(x.rows)}) < x.rows:
        return None
    s = gram(x)
    best, solutions = None, {}
    for face in faces(x.rows, mode):
        for value, lengths in candidates_for(x, s, mode, face):
            if not (z3.is_rational_value(value) or z3.is_algebraic_value(value)):
                raise ArithmeticError(value)
            if best is None or truth(value < best):
                best, solutions = value, {}
            if truth(value == best):
                solutions[face] = lengths
    if best is None or not solutions:
        raise ArithmeticError("Missing optimal witness")
    return best, solutions


if __name__ == "__main__":
    import json
    import sys

    result = exact(json.load(sys.stdin), sys.argv[1] if len(sys.argv) > 1 else CLOCK)
    if result is None:
        print("unbounded")
    else:
        det, estimates = result
        print("determinant", det.sexpr())
        for form, lengths in estimates.items():
            print(list(zip(form, (t.sexpr() for t in lengths))))
