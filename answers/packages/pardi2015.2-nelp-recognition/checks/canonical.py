"""Exact inference on rooted weighted tree sets. Arithmetic uses fractions."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import chain, combinations, product
from math import isqrt


def subsets(values):
    values = tuple(values)
    for n in range(len(values) + 1):
        yield from combinations(values, n)


def row(n, i, j):
    if i == j:
        return i
    if i > j:
        i, j = j, i
    return n + i * (2 * n - i - 1) // 2 + j - i - 1


def tree(values):
    """Tip depths, then pairwise ancestor depths in lexicographic pair order."""
    t = tuple(map(F, values))
    n = (isqrt(1 + 8 * len(t)) - 1) // 2
    if n < 1 or len(t) != n * (n + 1) // 2:
        raise ValueError("a nonempty triangular depth array is required")
    if min(t) < 0:
        raise ValueError("negative depth")
    for i, j in combinations(range(n), 2):
        a = t[row(n, i, j)]
        if a >= min(t[i], t[j]):
            raise ValueError("ancestor not strictly above both tips")
        for k in range(n):
            if a < min(t[row(n, i, k)], t[row(n, k, j)]):
                raise ValueError("inconsistent common-prefix depths")
    return t


def normalize(data):
    s = tuple(sorted(set(map(tree, data))))
    if not s or len({len(t) for t in s}) != 1:
        raise ValueError("supply trees on one fixed, nonempty taxon set")
    return s, (isqrt(1 + 8 * len(s[0])) - 1) // 2


def common(p, q):
    """Check that paths agree up to the last vertex common to both."""
    i = 0
    while i < min(len(p), len(q)) and p[i] == q[i]:
        i += 1
    if {v for v, _ in p[i:]} & {v for v, _ in q[i:]}:
        return None
    return p[i-1][1] if i else F(0)


def arcs(p):
    prev, d = 0, F(0)
    for v, e in p:
        yield prev, v, e - d
        prev, d = v, e


def positive_paths(n, k, t, x, depths):
    # Internal vertices are numbered 1 through k in topological order.
    need = {t[row(n, x, i)] for i in range(n) if i != x} - {F(0)}
    extra = sorted(d for d in depths[x] - need if d < t[x])
    for r in range(min(k - len(need), len(extra)) + 1):
        for more in combinations(extra, r):
            ds = sorted(need.union(more))
            for ids in combinations(range(1, k + 1), len(ds)):
                yield tuple(zip(ids, ds)) + ((k + 1 + x, t[x]),)


def wanted(n, k, t, depths):
    choices = [tuple(positive_paths(n, k, t, i, depths)) for i in range(n)]

    def visit(paths):
        x = len(paths)
        if x == n:
            yield frozenset(chain.from_iterable(map(arcs, paths)))
            return
        for p in choices[x]:
            if all(common(q, p) == t[row(n, i, x)] for i, q in enumerate(paths)):
                yield from visit(paths + (p,))

    return set(visit(()))


def trails(edges, n, k):
    incoming = defaultdict(list)
    for u, v, w in edges:
        incoming[v].append((u, w))

    def paths(v):
        if v == 0:
            yield ()
        for u, w in incoming[v]:
            for p in paths(u):
                yield p + ((v, w + (p[-1][1] if p else 0)),)
    return [tuple(paths(k + i + 1)) for i in range(n)]


def forbidden(s, n, k, edges, depths, bit):
    """Block impossible prefixes of compatible taxon-path families."""
    choices = []
    for x, candidates in enumerate(trails(edges, n, k)):
        good = []
        for p in candidates:
            mask = sum(bit[a] for a in arcs(p))
            if any(d not in depths[x] for _, d in p[:-1]):
                yield mask
                continue
            good.append((p, mask))
        choices.append(good)

    def visit(paths, mask, possible):
        x = len(paths)
        if x == n:
            return
        for p, bits in choices[x]:
            lca = [common(q, p) for q in paths]
            if None in lca:
                continue
            rest = [t for t in possible if t[x] == p[-1][1]
                    and all(t[row(n, i, x)] == d for i, d in enumerate(lca))]
            if not rest:
                yield mask | bits
            else:
                yield from visit(paths + (p,), mask | bits, rest)

    yield from visit((), 0, s)


class Diagram:
    """Ordered binary decisions, sharing every identical pair of continuations."""

    def __init__(self):
        self.nodes = [(0, 0, 0), (0, 1, 1)]
        self.unique = {}
        self.cache = {}

    def branch(self, bit, lo, hi):
        if lo == hi:
            return lo
        key = bit, lo, hi
        if key not in self.unique:
            self.unique[key] = len(self.nodes)
            self.nodes.append(key)
        return self.unique[key]

    def combine(self, use_and, x, y):
        if y < x:
            return self.combine(use_and, y, x)
        if x == y:
            return x
        if x < 2:
            return y if x == int(use_and) else x
        key = use_and, x, y
        if key not in self.cache:
            a, l, h = self.nodes[x]
            b, u, v = self.nodes[y]
            if a < b:
                u = v = y
            elif b < a:
                l = h = x
            lo = self.combine(use_and, l, u)
            hi = self.combine(use_and, h, v)
            self.cache[key] = self.branch(min(a, b), lo, hi)
        return self.cache[key]

    def term(self, mask, accept):
        k = int(accept)
        while mask:
            bit = 1 << (mask.bit_length() - 1)
            k = self.branch(bit, int(not accept), k)
            mask ^= bit
        return k

    def disjoin(self, masks):
        k = 0
        for m in sorted(masks):
            k = self.combine(False, k, self.term(m, True))
        return k

    def restrict(self, root, bad):
        # Conjoin a negative clause. Skip variables absent from its mask.
        cache = {}

        def visit(k, mask):
            if not k or not mask:
                return 0
            if k == 1:
                return self.term(mask, False)
            if (k, mask) in cache:
                return cache[k, mask]
            bit, lo, hi = self.nodes[k]
            a = mask & -mask
            if a < bit:
                result = self.branch(a, k, visit(k, mask ^ a))
            elif a == bit:
                result = self.branch(bit, lo, visit(hi, mask ^ bit))
            else:
                result = self.branch(bit, visit(lo, mask), visit(hi, mask))
            cache[k, mask] = result
            return result

        return visit(root, bad)

    def compact(self, root):
        result = Diagram()
        copied = {0: 0, 1: 1}

        def visit(k):
            if k not in copied:
                bit, lo, hi = self.nodes[k]
                copied[k] = result.branch(bit, visit(lo), visit(hi))
            return copied[k]

        return result, visit(root)


def decision(required, bad, bit):
    graph = Diagram()
    root = 1
    for family in sorted(required, key=len):
        positive = graph.disjoin(sum(bit[a] for a in p) for p in family)
        root = graph.combine(True, root, positive)
    for j, mask in enumerate(sorted(set(bad), key=lambda v: (v.bit_count(), v))):
        root = graph.restrict(root, mask)
        if root == 0:
            return None
        if j % 64 == 0:
            graph, root = graph.compact(root)
    graph, root = graph.compact(root)
    return root, tuple(graph.nodes)


def recover(layers):
    if not layers:
        return 0
    root, nodes = layers
    selected = 0
    while root > 1:
        bit, lo, hi = nodes[root]
        if lo:
            root = lo
        else:
            selected |= bit
            root = hi
    if not root:
        raise ArithmeticError("infeasible formula")
    return selected


@dataclass(frozen=True)
class Plan:
    """A feasible signature and the saved formulas for its smallest host."""

    signature: tuple
    taxa: int
    internal: int
    edges: tuple
    layers: tuple

    def network(self):
        """Use root 0, the internal slots, then the taxa in the input order."""
        mask = recover(self.layers)
        return tuple(a for i, a in enumerate(self.edges) if mask & (1 << i))


def compile_set(data):
    """Test exactly the requested signature. An impossible class returns None."""
    s, n = normalize(data)
    if n == 1 and s[0][0] == 0:
        return Plan(s, 1, 0, (), ()) if len(s) == 1 else None
    depths = [{t[row(n, i, j)] for t in s for j in range(n) if i != j} - {F(0)}
              for i in range(n)]
    budget = sum(d < t[i] for t in s for i, column in enumerate(depths) for d in column)
    lower = max(len({t[row(n, i, j)] for j in range(n) if i != j} - {F(0)})
                for t in s for i in range(n))
    for k in range(lower, budget + 1):
        required = [wanted(n, k, t, depths) for t in s]
        if not all(required):
            continue
        edges = tuple(sorted(set(chain.from_iterable(chain.from_iterable(required)))))
        bit = {e: 1 << i for i, e in enumerate(edges)}
        layers = decision(required, forbidden(s, n, k, edges, depths, bit), bit)
        if layers is not None:
            return Plan(s, n, k, edges, tuple(layers))
    return None


def classes(data):
    """Generate realizable nonempty subsets of a finite tree dictionary."""
    universe, _ = normalize(data)
    for s in subsets(universe):
        if s and (plan := compile_set(s)) is not None:
            yield plan


def fit(observations, extra=()):
    """Minimize symmetric difference over the observations and optional extra trees."""
    y, _ = normalize(observations)
    universe, _ = normalize(chain(y, extra))
    # Break ties in favor of fewer unobserved predictions, then by the retained and new codes.
    others = tuple(t for t in universe if t not in y)
    for loss in range(len(y)):
        for added in range(min(loss, len(others)) + 1):
            for kept in combinations(y, len(y) - loss + added):
                for novel in combinations(others, added):
                    plan = compile_set(kept + novel)
                    if plan is not None:
                        return plan
    raise ArithmeticError("a single observed tree must be realizable")


def samples(planes, n, cap):
    """Meet every affine sign pattern in the box using rational points."""
    if n == 0:
        yield ()
        return
    cuts = {(F(0),) * n, (cap,) + (F(0),) * (n - 1)}
    lower = set()
    for c, a, *coeffs in planes:
        r = (c, *coeffs)
        lower.add(r)
        if a:
            cuts.add(tuple(-d / a for d in r))
    for u, v in product(cuts, repeat=2):
        lower.add(tuple(a - b for a, b in zip(u, v)))
    for z in samples(lower, n - 1, cap):
        values = {u[0] + sum(a * b for a, b in zip(u[1:], z)) for u in cuts}
        for t in sorted({(a + b) / 2 for a, b in product(values, repeat=2)}):
            if 0 <= t <= cap:
                yield (t, *z)


def sums_grid(r, obs, cap):
    """All subset sums of the sampled weight vectors of dimension r."""
    terms = {(F(0), *bits) for bits in product((F(0), F(1)), repeat=r)}
    terms.update((d,) + (F(0),) * r for d in obs)
    planes = {tuple(a - b for a, b in zip(u, v)) for u, v in product(terms, repeat=2)}
    result = set()
    for y in samples(planes, r, cap):
        if all(x > 0 for x in y):
            values = {F(0)}
            for x in y:
                values.update({d + x for d in values})
            result.update(values)
    return result


def global_fit(observations):
    """Unrestricted symmetric-difference minimum. The universal grid can be enormous."""
    y, n = normalize(observations)
    baseline = fit(y)
    if len(y) - len(baseline.signature) <= 1:
        return baseline
    # A single missing combination of observed depths proves the minimum is one.
    columns = [sorted(set(column)) for column in zip(*y)]
    for t in product(*columns):
        if t in y:
            continue
        try:
            tree(t)
        except ValueError:
            continue
        plan = compile_set((*y, t))
        if plan is not None:
            return plan
    h = 2 * len(y) - 1
    budget = len(y) * n * (h * (n - 1) + 1)
    obs = set(chain.from_iterable(y))
    cap = max(obs)
    grid = {F(0)}
    for r in range(1, budget + 1):
        grid.update(sums_grid(r, obs, cap))
    extra = set()
    for t in product(sorted(grid), repeat=len(y[0])):
        try:
            extra.add(tree(t))
        except ValueError:
            continue
    return fit(y, extra)
