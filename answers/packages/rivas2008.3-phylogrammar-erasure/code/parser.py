"""Inside probabilities for finite emitted forms, with all-gap terminal erasure."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod


@dataclass(frozen=True)
class Dual:
    """Exact value and one first derivative."""
    value: F
    slope: F = F(0)

    def __add__(self, other):
        other = as_dual(other)
        return Dual(self.value + other.value, self.slope + other.slope)

    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.value, -self.slope)

    def __sub__(self, other):
        return self + -as_dual(other)

    def __rsub__(self, other):
        return as_dual(other) + -self

    def __mul__(self, other):
        other = as_dual(other)
        return Dual(self.value * other.value,
                    self.slope * other.value + self.value * other.slope)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = as_dual(other)
        return Dual(self.value / other.value,
                    (self.slope * other.value - self.value * other.slope) / other.value**2)

    def __rtruediv__(self, other):
        return as_dual(other) / self

    def __bool__(self):
        return bool(self.value)


def as_dual(x):
    return x if isinstance(x, Dual) else Dual(F(x))


def value(x):
    return x.value if isinstance(x, Dual) else x


def emits(symbol):
    return symbol is not None and symbol != ""


@dataclass(frozen=True)
class Rule:
    parent: int
    children: tuple
    left: tuple
    right: tuple
    weight: object

    @property
    def silent(self):
        return not any(map(emits, self.left)) and not any(map(emits, self.right))


def solve(a, b):
    """Gauss–Jordan elimination with scalar or dual entries."""
    n = len(a)
    rows = [[*a[i], *b[i]] for i in range(n)]
    for i in range(n):
        j = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[j] = rows[j], rows[i]
        pivot = rows[i][i]
        rows[i] = [entry / pivot for entry in rows[i]]
        for j, row in enumerate(rows):
            if j != i:
                rows[j] = [x - row[i] * y for x, y in zip(row, rows[i], strict=True)]
    return tuple(tuple(row[n:]) for row in rows)


class Grammar:
    """Each emission contains at most one symbol per track on either side."""

    def __init__(self, size, rules):
        self.size = size
        self.rules = tuple(rules)
        self.hidden = tuple(rule for rule in self.rules if rule.silent)
        self.visible = tuple(rule for rule in self.rules if not rule.silent)
        self.eye = tuple(tuple(F(i == j) for j in range(size)) for i in range(size))

    def nullable_map(self, point):
        out = [F(0)] * self.size
        for rule in self.hidden:
            out[rule.parent] += rule.weight * prod(point[i] for i in rule.children)
        return tuple(out)

    def jacobian(self, point):
        jac = [[F(0)] * self.size for _ in range(self.size)]
        for rule in self.hidden:
            if len(rule.children) == 1:
                child, = rule.children
                jac[rule.parent][child] += rule.weight
            elif len(rule.children) == 2:
                left, right = rule.children
                jac[rule.parent][left] += rule.weight * point[right]
                jac[rule.parent][right] += rule.weight * point[left]
        return jac

    def residual(self, point):
        return tuple(tuple(self.eye[i][j] - row[j] for j in range(self.size))
                     for i, row in enumerate(self.jacobian(point)))

    def nullable_linear(self):
        if any(len(rule.children) > 1 for rule in self.hidden):
            raise ValueError("this nullable system is nonlinear")
        zero = (F(0),) * self.size
        out = solve(self.residual(zero), tuple((x,) for x in self.nullable_map(zero)))
        return tuple(row[0] for row in out)

    def nullable_bounds(self, rounds):
        lo, hi = (F(0),) * self.size, (F(1),) * self.size
        for _ in range(rounds):
            lo, hi = self.nullable_map(lo), self.nullable_map(hi)
        return lo, hi

    def nullable_with_derivative(self, root):
        mapped = tuple(as_dual(x) for x in self.nullable_map(root))
        if tuple(x.value for x in mapped) != root:
            raise ValueError("provided nullable vector must solve the scalar equations")
        residual = tuple(tuple(value(x) for x in row) for row in self.residual(root))
        solved = solve(residual, tuple((x.slope,) for x in mapped))
        return tuple(Dual(x, row[0]) for x, row in zip(root, solved, strict=True))

    def likelihood(self, words, start=0, nullable=None, *, right_linear=False):
        words = tuple(tuple(w) for w in words)
        q = self.nullable_linear() if nullable is None else nullable
        ends = tuple(map(len, words))
        if not any(ends):
            return q[start]
        closure = solve(self.residual(q), self.eye)
        zeros = (0,) * len(words)
        silent_binary = tuple(rule for rule in self.hidden if len(rule.children) == 2)
        lookup = {}
        spans = [[] for _ in range(sum(ends) + 1)]
        if right_linear:
            if any(len(rule.children) > 1 or any(map(emits, rule.right)) for rule in self.rules):
                raise ValueError("right-linear scan requires prefix-emitting unary rules")
            for lo in product(*(range(end + 1) for end in ends)):
                spans[sum(ends) - sum(lo)].append((lo, ends))
        else:
            bounds = (tuple((i, j) for j in range(end + 1) for i in range(j + 1))
                      for end in ends)
            for axes in product(*bounds):
                lo, hi = tuple(zip(*axes, strict=True))
                spans[sum(hi) - sum(lo)].append((lo, hi))

        def child(lo, hi):
            return q if lo == hi else lookup[lo, hi]

        for group in spans[1:]:
            for lo, hi in group:
                rhs = [F(0)] * self.size
                if silent_binary:
                    for split in product(*(range(a, b + 1) for a, b in
                                           zip(lo, hi, strict=True))):
                        if split in (lo, hi):
                            continue
                        left, right = child(lo, split), child(split, hi)
                        for rule in silent_binary:
                            a, b = rule.children
                            rhs[rule.parent] += rule.weight * left[a] * right[b]
                for rule in self.visible:
                    x = tuple(a + int(emits(c)) for a, c in zip(lo, rule.left, strict=True))
                    y = tuple(b - int(emits(c)) for b, c in zip(hi, rule.right, strict=True))
                    if any(a > b for a, b in zip(x, y, strict=True)):
                        continue
                    if any(emits(c) and words[j][lo[j]] != c for j, c in enumerate(rule.left)):
                        continue
                    if any(emits(c) and words[j][hi[j] - 1] != c for j, c in enumerate(rule.right)):
                        continue
                    if not rule.children:
                        if x == y:
                            rhs[rule.parent] += rule.weight
                    else:
                        parent, = rule.children
                        rhs[rule.parent] += rule.weight * child(x, y)[parent]
                lookup[lo, hi] = tuple(sum(a * b for a, b in zip(row, rhs, strict=True))
                                      for row in closure)
        return child(zeros, ends)[start]
