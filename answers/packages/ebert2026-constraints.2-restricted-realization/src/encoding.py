"""Multifurcating network reductions on integer-labelled leaves."""
from networks import hasse


def gates(nvars, clauses, selector=False):
    """Return total variables, including constants, and Boolean gate rows."""
    rows = []
    slot = nvars + int(selector)
    clauses = tuple(clauses)
    if any(len(c) != 3 or any(type(i) is not int or not 0 <= i < nvars for i in c)
           for c in clauses):
        raise ValueError("use positive clauses with three variable indices")
    zero = slot + len(clauses) * (2 if selector else 1)
    for a, b, c in clauses:
        rows.append((a, b, slot, zero))
        if selector:
            rows.append((c, nvars, slot+1, zero))
            rows.append((slot, slot+1, zero+1, zero))
            slot += 2
        else:
            rows.append((slot, c, zero+1, zero))
            slot += 1
    return zero+2, rows


class Encoding:
    """Construct the constraints and a candidate witness for a gate assignment."""

    def __init__(self, kind, variables, equations, *, strict=False, selector=None):
        if kind not in ("normal", "level1", "galled", "vertex-galled"):
            raise ValueError("unrecognized network class")
        self.kind = kind
        self.strict = strict
        self.variables = variables
        self.n = 0
        self.required = set()
        self.forbidden = set()
        self.a, self.b = self.fresh(), self.fresh()
        self.top = (self.a, self.b)
        self.copies = [(self.fresh(), self.fresh()) for _ in range(variables)]
        if kind == "level1":
            self.third_side()
        else:
            self.basic_anchor()
        self.below((self.a, self.copies[-2][0]), self.top)
        self.below((self.b, self.copies[-1][0]), self.top)
        for a, b, c, d in equations:
            p = self.copies[a][0], self.copies[b][1]
            q = self.copies[c][0], self.copies[d][1]
            if strict:
                r = p[0], q[0]
                for pair in (p, q, r):
                    self.define(pair)
                self.forbidden.update(((p, q), (q, p), (p, r)))
            else:
                self.required.update(((p, q), (q, p)))
        if selector is not None:
            p = self.copies[selector][0], self.copies[-2][1]
            q = self.copies[selector][0], self.copies[-1][1]
            self.define(p)
            self.define(q)
            self.weak = self.top, p
            self.strong = q, self.top

    def fresh(self):
        self.n += 1
        return self.n - 1

    def below(self, p, q):
        self.required.add((p, q))

    def define(self, p):
        if p[0] != p[1]:
            self.below((p[0], p[0]), p)

    def crossing(self, x, y):
        p = x, y
        if self.strict:
            self.define(p)
            self.forbidden.add((p, self.top))
        else:
            self.required.update(((p, self.top), (self.top, p)))

    def basic_anchor(self):
        self.neg = [self.fresh() for _ in self.copies]
        for (x, y), z in zip(self.copies, self.neg):
            self.crossing(x, z)
            self.crossing(y, z)
        codes = [z for pair in self.copies for z in pair] + self.neg
        if self.kind == "normal":
            self.twin = [self.fresh() for _ in self.neg]
            for p in self.copies + list(zip(self.neg, self.twin)):
                self.below(p, self.top)
            codes.extend(self.twin)
            self.markers = {x: self.fresh() for x in codes}
            for x, o in self.markers.items():
                self.below((x, x), self.top)
                self.below(self.top, (self.a, o))
                for y in [self.a, self.b, *codes]:
                    if y != x:
                        self.below((x, o), (y, o))
        else:
            self.h = self.fresh()
            for x in [self.a, self.b, *codes]:
                self.below((x, self.h), self.top)

    def third_side(self):
        self.s, self.h = self.fresh(), self.fresh()
        for x in [self.a, self.b, self.s]:
            self.below((x, self.h), self.top)
        self.crossing(self.a, self.s)
        self.crossing(self.b, self.s)
        self.extra = [(self.fresh(), self.fresh()) for _ in self.copies]
        for (x, y), copies in zip(self.extra, self.copies):
            self.below((x, x), (self.a, self.h))
            self.below((y, y), (self.b, self.h))
            self.below((x, y), self.top)
            for z in copies:
                self.below((z, z), (x, y))
                self.crossing(z, self.s)

    def witness(self, values):
        """Return the expanded Hasse network from bits without the final constants."""
        if len(values) + 2 != self.variables or any(v not in (0, 1) for v in values):
            raise ValueError("a bit for each original and auxiliary variable is required")
        values = (*values, 0, 1)
        family = {(1 << self.n) - 1, *(1 << i for i in range(self.n))}
        side = [1 << self.a, 1 << self.b]
        for v, (x, y) in zip(values, self.copies):
            side[v] |= (1 << x) | (1 << y)
        if self.kind == "level1":
            core = 1 << self.h
            for v, (x, y) in zip(values, self.extra):
                side[v] |= 1 << (x, y)[v]
                core |= 1 << (y, x)[v]
            family.update((core, side[0] | core, side[1] | core, (1 << self.s) | core))
        else:
            for v, z in zip(values, self.neg):
                side[1-v] |= 1 << z
            if self.kind == "normal":
                for v, z in zip(values, self.twin):
                    side[1-v] |= 1 << z
                family.update((side[0], side[1], side[0] | side[1]))
                for x, o in self.markers.items():
                    family.add((1 << x) | (1 << o))
            else:
                core = 1 << self.h
                family.update((side[0] | core, side[1] | core))
        return hasse(family)
