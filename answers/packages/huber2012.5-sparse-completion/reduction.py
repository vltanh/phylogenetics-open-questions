"""Signed not-all-equal clauses to unweighted trinet reports.

Literal 1 is false. Boolean gates may use negated wires directly.
"""
from grammar import bridge, cycle, root, sides, tip, union


def pair(a, b):
    return root(union(bridge(a), bridge(b)))


def t1(x, y, z):
    return pair(pair(tip(x), tip(y)), tip(z))


def wheel(left, right=()):
    return root(cycle(bridge(tip(0)), sides(*(tuple(bridge(tip(x)) for x in side)
                                            for side in (left, right)))))


def along(x, y):
    return wheel((x, y))


def disjunction(x, y, z):
    return [(-x, z, 1), (-y, z, 1), (x, y, -z)]


def build(n, clauses):
    if n < 1 or any(len(c) != 3 or not all(1 <= abs(i) <= n for i in c)
                    for c in clauses):
        raise ValueError("Variables must be numbered from 1 to n")
    symbols = [j for i in range(1, n + 1) for j in (i, -i)]
    blocks = ([(1, -1, v) for v in symbols] +
              [(i, -i, -i) for i in range(2, n + 1)] + list(clauses))
    literals = [v for block in blocks for v in block]

    def representative(v):
        return 3 * symbols.index(v) + 2

    def before(i, j):
        return i // 3 < j // 3 or (i // 3 == j // 3 and (i + 1) % 3 == j % 3)

    reports = []
    for i, u in enumerate(literals):
        x = 2*i + 1
        reports.append(along(x, x+1))
        j = representative(u)
        y = 2*j + 1
        if i != j:
            reports.append(along(x, y) if before(i, j) else along(y, x))
        for k in range(len(literals)):
            if before(k, i):
                reports.append(t1(x, x+1, 2*k+1))
                reports.append(t1(x, x+1, 2*k+2))

    def realize(values):
        if len(values) != n or values[0]:
            raise ValueError("Supply a Boolean value per variable with the first false")
        colors = [bool(values[abs(v)-1]) ^ (v < 0) for v in literals]
        if any(len(set(colors[i:i+3])) == 1 for i in range(0, len(colors), 3)):
            return None

        def side(color):
            slots = [i for i, c in enumerate(colors) if c == color]
            order = sorted(slots, key=lambda i: sum(before(j, i) for j in slots))
            return tuple(x for i in order for x in (2*i+1, 2*i+2))

        return wheel(side(False), side(True))

    return reports, realize
