"""Finite incidence tests and nonrecursive construction of bounded networks."""
from collections import defaultdict
from dataclasses import dataclass

from thresholds import components_from_reach


def subset(s, t):
    return (s & t) == s


def pair_mask(p):
    return 1 << p[0] | 1 << p[1]


@dataclass(frozen=True)
class Problem:
    """Leaf subsets, including the singleton and pair labels, are bit masks."""

    n: int
    support: tuple
    raw: tuple
    strict: tuple
    apart: tuple
    comparable: tuple

    @property
    def root(self):
        return (1 << self.n) - 1


def problem(n, relation, incomparable=(), comparable=()):
    if n < 1:
        raise ValueError("expected a nonempty leaf set")

    def masks(pairs):
        return tuple(sorted({(pair_mask(p), pair_mask(q)) for p, q in pairs}))

    raw, apart, comp = map(masks, (relation, incomparable, comparable))
    labels = {1 << j for j in range(n)}
    for p, q in raw + apart + comp:
        labels.update((p, q))
    if any(p >= 1 << n for p in labels):
        raise ValueError("label outside the leaf set")
    scc = components_from_reach(raw)
    strict = tuple((p, q) for p, q in raw if scc[p] != scc[q])
    return Problem(n, tuple(sorted(labels)), raw, strict, apart, comp)


def compatible(i, mu):
    """Test the constraints on a closed profile with all endpoints included."""
    return (all(subset(mu[p], mu[q]) for p, q in i.raw)
            and all(not subset(mu[q], mu[p]) for p, q in i.strict)
            and all(not subset(mu[p], mu[q]) and not subset(mu[q], mu[p])
                    for p, q in i.apart)
            and all(subset(mu[p], mu[q]) or subset(mu[q], mu[p])
                    for p, q in i.comparable))


def close(i, mu, banned):
    """Force inclusions, rejecting an irreversible obstruction."""
    while True:
        before = mu.copy()
        for p, q in i.raw:
            mu[q] |= mu[p]
        for q in i.support:
            for p in i.support:
                if subset(p, mu[q]):
                    mu[q] |= mu[p]
            if mu[q] & banned[q]:
                return False
        if mu == before:
            break
    if any(subset(q, mu[p]) for p, q in i.strict):
        return False
    if any(subset(p, mu[q]) or subset(q, mu[p]) for p, q in i.apart):
        return False
    return all(not (p & banned[q] and q & banned[p]) for p, q in i.comparable)


def profiles(i):
    """Enumerate admissible profiles by including or excluding each undecided bit."""
    mu = {p: p for p in i.support}
    banned = {p: 0 if p & (p-1) else i.root ^ p for p in i.support}
    for p, q in i.apart:
        if p.bit_count() == 1:
            banned[q] |= p
        if q.bit_count() == 1:
            banned[p] |= q
    stack = [(mu, banned)]
    while stack:
        mu, banned = stack.pop()
        if not close(i, mu, banned):
            continue
        for p in i.support:
            undecided = i.root ^ (mu[p] | banned[p])
            if undecided:
                bit = undecided & -undecided
                larger = mu.copy()
                larger[p] |= bit
                stack.append((larger, banned.copy()))
                banned[p] |= bit
                stack.append((mu, banned))
                break
        else:
            if compatible(i, mu):
                yield mu


def choose_children(s, pending, table, degree):
    """A finite set cover on the pending labels, with a cardinality bound."""
    if not pending:
        return ()
    goal = (1 << len(pending)) - 1
    best = {0: ()}
    candidates = []
    t = (s - 1) & s
    while t:
        if t in table:
            candidates.append(t)
        t = (t - 1) & s
    for t in sorted(candidates, key=lambda t: (-t.bit_count(), t)):
        cover = sum(1 << j for j, p in enumerate(pending) if subset(p, t))
        if not cover:
            continue
        for mask, children in list(best.items()):
            if len(children) >= degree:
                continue
            both = mask | cover
            if both == goal:
                return children + (t,)
            if both not in best or len(children) + 1 < len(best[both]):
                best[both] = children + (t,)
    return None


def cover_table(i, mu, degree):
    """Proper submasks precede their supersets in numerical order."""
    if degree < 0:
        raise ValueError("expected a nonnegative degree bound")
    table = {}
    for s in range(1, i.root + 1):
        inside = [p for p in i.support if subset(p, s)]
        if any(not subset(mu[p], s) for p in inside):
            continue
        pending = [p for p in inside if mu[p] != s]
        children = choose_children(s, pending, table, degree)
        if children is not None:
            table[s] = children
    return table


@dataclass(frozen=True)
class Diagram:
    """A finite directed graph on range(size), with leaf vertices in label order."""

    size: int
    arcs: tuple
    leaf: tuple

    def as_dict(self, leaves):
        return {"size": self.size, "arcs": self.arcs,
                "leaf_vertices": dict(zip(leaves, self.leaf))}

    @classmethod
    def read(cls, data, leaves):
        if not isinstance(data, dict):
            raise ValueError("each diagram must be an object")
        names = data.get("leaf_vertices")
        if not isinstance(names, dict) or set(names) != set(leaves):
            raise ValueError("leaf_vertices must map the input leaves to vertex indices")
        arcs = data.get("arcs")
        if not isinstance(arcs, list) or not all(isinstance(a, list) and len(a) == 2 for a in arcs):
            raise ValueError("arcs must be a list of ordered pairs")
        return cls(data.get("size"), tuple(map(tuple, arcs)), tuple(names[x] for x in leaves))


def construct(i, table, binary):
    """Keep the subgraph reached from X and optionally split high indegrees."""
    todo = [i.root]
    seen = {i.root}
    parents = defaultdict(list)
    for u in todo:
        for v in table[u]:
            parents[v].append(u)
            if v not in seen:
                todo.append(v)
                seen.add(v)
    number = {}
    arcs = []
    for v in todo:
        width = max(1, len(parents[v])) if binary else 1
        for j in range(width):
            number[v, j] = len(number)
            if j:
                arcs.append((number[v, j], number[v, j-1]))
    for v in todo:
        for j, u in enumerate(parents[v]):
            slot = min(j + 1, len(parents[v]) - 1) if binary else 0
            arcs.append((number[u, 0], number[v, slot]))
    return Diagram(len(number), tuple(sorted(arcs)), tuple(number[1 << x, 0] for x in range(i.n)))


def full_support(i):
    return len(i.support) == i.n * (i.n + 1) // 2


def pair_table(i, mu):
    """Hasse diagram of the distinct named sets of an admissible full profile."""
    if not full_support(i):
        raise ValueError("the pair table requires every pair")
    named = set(mu.values())
    if i.root not in named:
        return None
    table = {}
    order = sorted(named, key=lambda t: (-t.bit_count(), t))
    for s in order:
        children = []
        for t in order:
            if t == s or not subset(t, s) or any(subset(t, u) for u in children):
                continue
            children.append(t)
            if len(children) > 2:
                return None
        table[s] = tuple(children)
    return table


def minimum_binary(i):
    """Minimize the order across all admissible profiles on full support."""
    if not full_support(i):
        raise ValueError("minimum binary order requires all leaf pairs in the support")
    best = None
    for mu in profiles(i):
        if best is not None and len(set(mu.values())) >= len(best):
            continue
        table = pair_table(i, mu)
        if table is not None:
            best = table
    return None if best is None else construct(i, best, True)


def network(i, degree, binary=False):
    if binary and degree != 2:
        raise ValueError("binary expansion requires outdegree bound two")
    if degree < 0:
        raise ValueError("expected a nonnegative degree bound")
    if degree < 2 and i.n > 1:
        return None
    for mu in profiles(i):
        table = (pair_table(i, mu) if degree == 2 and full_support(i)
                 else cover_table(i, mu, degree))
        if table is not None and i.root in table:
            return construct(i, table, binary)
    return None


def incidence(i, g):
    """Compute the local certificate of a given DAG, or return None on a failed test."""
    if type(g.size) is not int or g.size < 1:
        raise ValueError("a diagram needs a positive integer size")
    vertices = range(g.size)

    def valid(v):
        return type(v) is int and v in vertices

    if len(g.leaf) != i.n or not all(map(valid, g.leaf)) or len(set(g.leaf)) != i.n:
        raise ValueError("leaf vertices must be distinct indices in the diagram")
    children = [[] for _ in vertices]
    indegree = [0] * g.size
    for u, v in g.arcs:
        if not valid(u) or not valid(v):
            raise ValueError("arc endpoint outside the diagram")
        children[u].append(v)
        indegree[v] += 1
    if len(g.arcs) != len(set(g.arcs)):
        raise ValueError("duplicate arcs")
    if {v for v in vertices if not children[v]} != set(g.leaf):
        raise ValueError("the given leaves must be all and only the sinks")
    order = [v for v in vertices if not indegree[v]]
    for v in order:
        for w in children[v]:
            indegree[w] -= 1
            if not indegree[w]:
                order.append(w)
    if len(order) != g.size:
        raise ValueError("expected an acyclic diagram")
    clusters = [0] * g.size
    for x, v in enumerate(g.leaf):
        clusters[v] = 1 << x
    for v in reversed(order):
        for w in children[v]:
            clusters[v] |= clusters[w]
    marks = {}
    for p in i.support:
        candidates = [v for v in vertices if subset(p, clusters[v]) and
                      all(not subset(p, clusters[w]) for w in children[v])]
        if len(candidates) != 1:
            return None
        marks[p] = candidates[0]
    mu = {p: clusters[v] for p, v in marks.items()}
    return (marks, clusters) if compatible(i, mu) else None
