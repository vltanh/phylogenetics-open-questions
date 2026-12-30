"""Constructive exact minimum containing level on homogeneous SN hierarchies."""

from dataclasses import dataclass
from itertools import combinations, product


@dataclass(frozen=True)
class Network:
    root: int
    leaves: frozenset[int]
    arcs: tuple[tuple[int, int], ...]

    def ancestors(self):
        parents = {self.root: []}
        for source, target in self.arcs:
            parents.setdefault(source, [])
            parents.setdefault(target, []).append(source)
        return parents

    def check(self):
        parents = self.ancestors()
        children = {i: [] for i in parents}
        assert len(set(self.arcs)) == len(self.arcs)
        for parent, child in self.arcs:
            children[parent].append(child)
        assert self.leaves == frozenset(i for i, successors in children.items() if not successors)
        if len(parents) == 1:
            assert self.leaves == {self.root}
            return
        assert not parents[self.root] and len(children[self.root]) == 2
        assert all((len(parents[i]), len(children[i])) in {(1, 2), (2, 1), (1, 0)}
                   for i in parents if i != self.root)
        queue = [self.root]
        visited = {self.root}
        for parent in queue:
            for child in children[parent]:
                if child not in visited and set(parents[child]) <= visited:
                    visited.add(child)
                    queue.append(child)
        assert set(parents) == visited

    def switchings(self):
        parents = self.ancestors()
        switches = [v for v, ps in parents.items() if len(ps) == 2]
        fixed = {v: ps[0] for v, ps in parents.items() if len(ps) == 1}
        for state in product((0, 1), repeat=len(switches)):
            yield fixed | {v: parents[v][choice] for v, choice in zip(switches, state)}

    def displayed(self):
        triples = tuple(combinations(sorted(self.leaves), 3))
        return frozenset(t for parent in self.switchings()
                         for t in triplets_for_tree(parent, self.leaves, triples))

    def level(self):
        parents = self.ancestors()
        adjacent = {i: set(ps) for i, ps in parents.items()}
        for u, v in self.arcs:
            adjacent[u].add(v)
        reticulations = {v for v, ps in parents.items() if len(ps) == 2}
        time, stack = {}, []
        result = 0

        def visit(v, father):
            nonlocal result
            time[v] = len(time)
            low = time[v]
            for u in sorted(adjacent[v]):
                if u == father:
                    continue
                if u not in time:
                    stack.append((v, u))
                    child_low = visit(u, v)
                    low = min(low, child_low)
                    if child_low >= time[v]:
                        block = set()
                        while True:
                            edge = stack.pop()
                            block.update(edge)
                            if edge == (v, u):
                                break
                        if len(block) >= 3:
                            result = max(result, len(block & reticulations))
                elif time[u] < time[v]:
                    stack.append((v, u))
                    low = min(low, time[u])
            return low

        visit(self.root, None)
        return result


def triplet(a, b, c):
    return min(a, b), max(a, b), c


def triplets_for_tree(parent, leaves, triples):
    paths = {}
    for leaf in leaves:
        current = [leaf]
        while current[-1] in parent:
            current.append(parent[current[-1]])
        paths[leaf] = current[::-1]

    def common_depth(a, b):
        depth = 0
        for u, v in zip(paths[a], paths[b]):
            if u != v:
                break
            depth += 1
        return depth

    for a, b, c in triples:
        alternatives = ((a, b, c), (a, c, b), (b, c, a))
        yield max(alternatives, key=lambda t: common_depth(t[0], t[1]))


def all_networks(n, r):
    """Enumerate all rooted binary networks with n named leaves and r reticulations.

    Internal vertices are numbered in topological order after the leaf IDs.
    Enumeration deliberately permits repeated topology orderings.
    """
    leaves = frozenset(range(n))
    if n == 1 and r == 0:
        yield Network(0, leaves, ())
        return
    internal = n + 2 * r - 1
    for retics in combinations(range(1, internal), r):
        open_slots = [1 if v in retics else 2 for v in range(internal)]
        indegrees = [0] + [2 if v in retics else 1 for v in range(1, internal)] + [1] * n

        def visit(v, edges):
            if v == len(indegrees):
                yield Network(n, leaves, tuple(edges))
                return
            available = [u for u in range(min(v, internal)) if open_slots[u]]
            target = v + n if v < internal else v - internal
            for chosen in combinations(available, indegrees[v]):
                for u in chosen:
                    open_slots[u] -= 1
                    edges.append((u + n, target))
                yield from visit(v + 1, edges)
                for u in chosen:
                    open_slots[u] += 1
                    edges.pop()

        yield from visit(1, [])


def universal(n):
    """Display every rooted triplet on n leaves with at most n-1 reticulations."""
    if n == 1:
        return Network(0, frozenset({0}), ())
    if n == 2:
        return Network(2, frozenset({0, 1}), ((2, 0), (2, 1)))
    root = n
    retics = tuple(range(n + 1, 2 * n))
    arcs = [(u, v) for v, u in enumerate(retics, start=1)]
    fresh = 2 * n

    def comb(leaves):
        nonlocal fresh
        parent = leaves[-1]
        for leaf in reversed(leaves[:-1]):
            arcs.extend(((fresh, leaf), (fresh, parent)))
            parent = fresh
            fresh += 1
        return parent

    arcs.append((root, comb((0, *retics))))
    arcs.append((root, comb(retics)))
    return Network(root, frozenset(range(n)), tuple(arcs))


def sn_hierarchy(leaves, required):
    obligations = {(a, b): set() for a, b in combinations(sorted(leaves), 2)}
    for a, b, c in required:
        obligations[min(a, c), max(a, c)].add(b)
        obligations[min(b, c), max(b, c)].add(a)

    def closure(a, b):
        queue = [a, b]
        accepted = {a, b}
        for j, y in enumerate(queue):
            for x in queue[:j]:
                new = obligations[min(x, y), max(x, y)] - accepted
                queue.extend(sorted(new))
                accepted.update(new)
        return frozenset(accepted)

    sets = {frozenset({u}) for u in leaves} | {frozenset(leaves)}
    sets.update(closure(a, b) for a, b in combinations(sorted(leaves), 2))
    ordered = sorted(sets, key=lambda A: (len(A), tuple(sorted(A))))
    children = {A: [] for A in ordered}
    for j, A in enumerate(ordered[:-1]):
        parent = next(B for B in ordered[j + 1:] if A < B)
        children[parent].append(A)
    return children


def quotient(leaves, required, children):
    order = {x: i for i, child in enumerate(children) for x in child}
    row_by_children = {}
    rows = set()
    for triple in combinations(sorted(leaves), 3):
        a, b, c = triple
        K = tuple(sorted(order[x] for x in triple))
        if len(set(K)) != 3:
            continue
        row = frozenset(triplet(order[x], order[y], order[z])
                        for x, y, z in [(a, b, c), (a, c, b), (b, c, a)]
                        if (x, y, z) in required)
        if K in row_by_children and row_by_children[K] != row:
            raise ValueError("the maximal SN sets have a nonuniform quotient")
        row_by_children[K] = row
        rows.update(row)
    return frozenset(rows)


def local_optimum(n, required):
    if n <= 2:
        return universal(n)
    for r in range(n - 1):
        for candidate in all_networks(n, r):
            if required <= candidate.displayed():
                return candidate
    return universal(n)


def sides(k):
    return 5 * k + 3


def limit(k):
    width = sides(k)
    return width * (2 * width ** 2 + 2) * (width + 1)


def above(leaves, required, a, b):
    return all(triplet(a, c, b) not in required for c in leaves)


def link_graph(leaves, required):
    def same(x, y, a, b):
        return ((triplet(x, a, b) in required) == (triplet(y, a, b) in required)
                and (triplet(x, b, a) in required) == (triplet(y, b, a) in required)
                and (triplet(a, b, x) in required) == (triplet(a, b, y) in required))

    return {x: tuple(y for y in sorted(leaves - {x})
                     if above(leaves, required, x, y)
                     and all(same(x, y, a, b) for a, b in combinations(leaves - {x, y}, 2)))
            for x in sorted(leaves)}


def find_run(leaves, required, k):
    """Return a path with L + 1 edges in the directed link graph."""
    if len(leaves) < sides(k) + 2:
        return None
    links = link_graph(leaves, required)
    paths = {x: (x,) for x in links}
    for _ in range(sides(k) + 1):
        paths = {x: (x, *next(paths[y] for y in ys if y in paths))
                 for x, ys in links.items() if any(y in paths for y in ys)}
        if not paths:
            return None
    result = next(iter(paths.values()))
    if len(set(result)) != len(result):
        raise ValueError("a run repeated a taxon outside the promised domain")
    return result


def reduce_runs(leaves, required, k):
    """Thin long runs in a cherry-free reflective instance, recording insertions."""
    restore = []
    while path := find_run(leaves, required, k):
        restore.append(path)
        leaves = leaves - {path[0]}
        required = frozenset(t for t in required if path[0] not in t)
    return leaves, required, restore


def side_pair(network, path):
    parents = network.ancestors()
    stems = {parents[x][0] for x in network.leaves}
    assert len(stems) == len(network.leaves)
    first = {}
    for j in range(1, len(path)):
        p = parents[path[j]][0]
        while len(parents[p]) == 1 and parents[p][0] in stems:
            p = parents[p][0]
        if p in first:
            return first[p], j
        first[p] = j
    raise ValueError("no duplicate side among the retained run labels")


def insert_above(network, y, a):
    """Insert leaf a beside the stem of y, including the root case."""
    parents = network.ancestors()
    p, = parents[y]
    assert len(parents[p]) <= 1 and a not in parents
    u = max(max(parents), a) + 1
    arcs = tuple((v, u if w == p else w) for v, w in network.arcs)
    return Network(u if network.root == p else network.root,
                   network.leaves | {a}, arcs + ((u, a), (u, p)))


def relabel(network, mapping):
    def value(i):
        return mapping.get(i, i)

    return Network(value(network.root), frozenset(map(value, network.leaves)),
                   tuple((value(a), value(b)) for a, b in network.arcs))


def expand(network, restore):
    """Move each missing label along its recorded path, then insert it."""
    for path in reversed(restore):
        i, _ = side_pair(network, path)
        network = relabel(network, {path[t]: path[t - 1] for t in range(1, i)})
        network = insert_above(network, path[i], path[i - 1])
    return network


def ladder(order, mobile):
    """Put the mobile leaf on a reticulation fed by both ends of a caterpillar."""
    leaves = frozenset((*order, mobile))
    root = max(leaves) + 1
    hybrid = root + 1
    arcs = [(root, hybrid), (root, root + 2), (hybrid, mobile)]
    for i, x in enumerate(order, start=root + 2):
        arcs.extend(((i, x), (i, i + 1 if i < root + 1 + len(order) else hybrid)))
    return Network(root, leaves, tuple(arcs))


def test_budget(leaves, required, k):
    """Search all masses through k, trying a direct one-reticulation witness first."""
    taxa = tuple(sorted(leaves))
    n = len(taxa)
    ambiguous = len(required) > n * (n - 1) * (n - 2) // 6
    if ambiguous and k >= 1:
        for m in taxa:
            order = sorted(leaves - {m}, key=lambda y: sum(
                above(leaves, required, x, y) for x in leaves - {y, m}))
            candidate = ladder(order, m)
            if required <= candidate.displayed():
                return candidate

    index = {x: i for i, x in enumerate(taxa)}
    target = frozenset(triplet(index[a], index[b], index[c]) for a, b, c in required)
    for r in range(int(ambiguous), k + 1):
        for net in all_networks(n, r):
            if target <= net.displayed():
                mapping = dict(enumerate(taxa))
                mapping.update({i: max(taxa) + 1 + i - n for i in net.ancestors() if i >= n})
                return relabel(net, mapping)
    return None


def trial(n, required, k):
    """Decide a mass cap on a cherry-free reflective quotient with n labels."""
    if k < 0:
        return None
    if n <= 2:
        return universal(n)
    if k >= n - 1:
        return universal(n)
    if k <= 1 and any({(a, b, c), (a, c, b), (b, c, a)} <= required
                      for a, b, c in combinations(range(n), 3)):
        return None
    active, data, restore = reduce_runs(frozenset(range(n)), required, k)
    if len(active) > limit(k):
        return None
    witness = test_budget(active, data, k)
    if witness is None:
        return None
    # Keep internal identifiers outside the original local label range.
    witness = relabel(witness, {v: n + i for i, v in
                                 enumerate(sorted(witness.ancestors().keys() - active))})
    return expand(witness, restore)


def local_reflective(n, required):
    for k in range(n):
        witness = trial(n, required, k)
        if witness is not None:
            return witness
    raise AssertionError("the universal bound failed")


def graft(root_network, children):
    """Replace local leaves by the given networks on disjoint taxon sets."""
    if len(children) == 0:
        return root_network
    leaves = frozenset().union(*(child.leaves for child in children))
    next_free = max(leaves) + 1
    combined = []

    def reserve(network, mapping):
        nonlocal next_free
        for i in network.ancestors():
            if i not in mapping:
                mapping[i] = next_free
                next_free += 1
        combined.extend((mapping[u], mapping[v]) for u, v in network.arcs)
        return mapping[network.root]

    child_roots = {i: reserve(network, {x: x for x in network.leaves})
                   for i, network in enumerate(children)}
    actual_root = reserve(root_network, child_roots)
    return Network(actual_root, leaves, tuple(combined))


def solve(leaves, required):
    """Minimum level on dense inputs with uniform SN quotients."""
    return assemble(leaves, required, local_optimum)


def solve_reflective(leaves, required):
    """Minimum level, assuming an exact reflector exists. Reflectivity is a promise."""
    return assemble(leaves, required, local_reflective)


def assemble(leaves, required, local_solver):
    leaves = frozenset(leaves)
    required = frozenset(required)
    if (not leaves or any(a >= b or len({a, b, c}) != 3 or {a, b, c} - leaves
                          for a, b, c in required)):
        raise ValueError("invalid triplet record")
    if len({frozenset(t) for t in required}) != len(list(combinations(leaves, 3))):
        raise ValueError("triplet set is not dense")
    hierarchy = sn_hierarchy(leaves, required)

    def descend(S):
        if len(S) == 1:
            return Network(next(iter(S)), S, ())
        children = hierarchy[S]
        local = local_solver(len(children), quotient(S, required, children))
        return graft(local, [descend(child) for child in children])

    return descend(leaves)
