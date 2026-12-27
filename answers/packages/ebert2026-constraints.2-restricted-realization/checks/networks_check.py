"""Cross-check family enumeration, closure and gate constructions using graph reachability."""
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from encoding import Encoding, gates
import networks
from verify import direct_required_modes


def ancestry(graph):
    desc = {}
    visiting = set()

    def visit(v):
        if v not in desc:
            assert v not in visiting
            visiting.add(v)
            desc[v] = {v}.union(*(visit(w) for w in graph[v]))
            visiting.remove(v)
        return desc[v]

    for v in graph:
        visit(v)
    return desc


def blocks(graph):
    """Undirected biconnected blocks by DFS and a stack of edges."""
    adj = {v: set(children) for v, children in graph.items()}
    for v, children in graph.items():
        for z in children:
            adj[z].add(v)
    stack = []
    order = {}
    result = []

    def visit(v, parent=None):
        order[v] = len(order)
        low = order[v]
        for child in adj[v]:
            if child not in order:
                stack.append((v, child))
                edge = len(stack)-1
                childlow = visit(child, v)
                low = min(low, childlow)
                if childlow >= order[v]:
                    block = stack[edge:]
                    del stack[edge:]
                    result.append({x for e in block for x in e})
            elif child != parent and order[child] < order[v]:
                stack.append((v, child))
                low = min(low, order[child])
        return low

    visit(next(iter(graph)))
    assert len(order) == len(graph)
    return [b for b in result if len(b) >= 3]


def check_class(graph, n, kind):
    desc = ancestry(graph)
    assert {v for v in graph if not graph[v]} == set(range(n))
    assert sum(len(d) == len(desc) for d in desc.values()) == 1
    parents = {v: set() for v in graph}
    for v, children in graph.items():
        assert len(set(children)) == len(children)
        for u in children:
            parents[u].add(v)
            assert not any(w != u and u in desc[w] for w in children)
    for v, children in graph.items():
        assert len(children) != 1 or len(parents[v]) > 1
        assert len(parents[v]) <= 1 or len(children) == 1
        assert not children or any(len(parents[w]) == 1 for w in children)
    if kind != "normal":
        cycles = blocks(graph)
        for block in cycles:
            sinks = [v for v in block if len(parents[v] & block) > 1]
            assert len(sinks) == 1
            if kind != "level1":
                assert len(parents[sinks[0]]) == 2
                assert sum(len(parents[x] & block) for x in block) == len(block)
        if kind == "vertex-galled":
            assert all(a.isdisjoint(b) for a, b in combinations(cycles, 2))
    return desc


def evaluate(desc, pairs):
    least = {}
    for p in pairs:
        x, y = p
        common = {v for v in desc if x in desc[v] and y in desc[v]}
        lowest = [v for v in common if not ((desc[v] - {v}) & common)]
        least[p] = lowest[0] if len(lowest) == 1 else None
    return least


def satisfies(desc, least, mode, p, q, require_ancestors=False):
    u, v = least[p], least[q]
    if u is None or v is None:
        return not require_ancestors and mode in ("not_le", "not_lt")
    if mode == "eq":
        return u == v
    if mode == "lt":
        return u != v and u in desc[v]
    return u not in desc[v] or (mode == "not_lt" and u == v)


def search_check():
    rng = random.Random(4219)
    n = 4
    pairs = list(combinations_with_replacement(range(n), 2))
    all_rows = list(product(pairs, repeat=2))
    for kind in networks.CLASSES:
        refs = []
        for family in networks.families(n, kind):
            desc = check_class(networks.hasse(family), n, kind)
            clusters = {sum(1 << x for x in d if x >= 0) for d in desc.values()}
            assert clusters == family
            least = evaluate(desc, pairs)
            for p in pairs:
                mask = (None if least[p] is None else
                        sum(1 << x for x in desc[least[p]] if x >= 0))
                assert mask == networks.join(family, p)
            refs.append((desc, least))
        for mode, strict in product(("strict", "strict-lca", "weak"), (False, True)):
            options = dict(forbidden_mode=mode, strict_required=strict)
            for _ in range(4):
                required = rng.choices(all_rows, k=rng.randrange(1, 4))
                forbidden = rng.choices(all_rows, k=rng.randrange(1, 4))
                rows = direct_required_modes(required, forbidden, mode, strict)
                def accepts(d, lca):
                    return all(satisfies(d, lca, op, p, q, mode == "strict-lca")
                               for op, p, q in rows)
                feasible = [(d, l) for d, l in refs if accepts(d, l)]
                answer = networks.realize(n, required, forbidden, kind, **options)
                assert bool(feasible) == (answer is not None)
                if answer is None:
                    continue
                desc = check_class(answer, n, kind)
                assert accepts(desc, evaluate(desc, pairs))
                p, q = rng.choice(all_rows)
                weak, conditional = rng.choice((False, True)), rng.choice((False, True))
                wanted = all(((l[p] is not None and l[q] is not None) and
                              (l[p] in d[l[q]]) and (weak or l[p] != l[q])) or
                             (conditional and (l[p] is None or l[q] is None))
                             for d, l in feasible)
                assert wanted == networks.forced(n, required, forbidden, kind, p, q,
                                                 weak=weak, conditional=conditional, **options)
    # The target has incomparable minimal ancestors in this normal family.
    family = {1, 2, 4, 8, 7, 11, 15}
    assert networks.valid(family, "normal")
    assert not networks.valid(family, "level1")
    p, q = (0, 0), (0, 1)
    assert networks.join(family, q) is None
    assert networks.accepts(family, [("not_lt", p, q)], "strict")
    assert not networks.accepts(family, [("not_lt", p, q)], "strict-lca")
    u, a, b = (2, 3), (0, 2), (0, 3)
    req = [(a, u), (b, u), ((1, 1), a), ((1, 1), b)]
    forbid = [(p, q)]
    assert networks.realize(4, req, forbid, "normal") is not None
    assert networks.realize(4, req, forbid, "normal", forbidden_mode="strict-lca") is None
    assert networks.realize(4, req, forbid, "level1") is None
    assert not networks.forced(4, req, forbid, "normal", p, q)
    assert networks.forced(4, req, forbid, "normal", p, q, conditional=True)
    # Fan with a three-parent hybrid.
    fan = {1, 2, 4, 8, 3, 5, 9, 15}
    assert networks.valid(fan, "level1")
    assert not networks.valid(fan, "galled")
    u = (1, 2)
    req = [((0, i), u) for i in (1, 2, 3)]
    for p in ((1, 3), (2, 3)):
        req += [(p, u), (u, p)]
    assert networks.realize(4, req, [], "level1") is not None
    assert networks.realize(4, req, [], "galled") is None
    # Two cycles that share only the common apex.
    shared = {1, 2, 4, 8, 16, 32, 3, 5, 24, 40, 63}
    assert networks.valid(shared, "galled")
    assert not networks.valid(shared, "vertex-galled")
    # Separate the bottom of the upper cycle from the top of the lower one.
    stacked = {1, 2, 4, 8, 16, 3, 5, 7, 15, 23, 31}
    assert networks.valid(stacked, "vertex-galled")
    check_class(networks.hasse(stacked), 5, "vertex-galled")
    print("PASS: cluster predicates, arc reachability, comparisons, construction and forced queries")


def reduction_check():
    for kind, strict, selector in product(networks.CLASSES, (False, True), (False, True)):
        nvars = 3
        clauses = [(0, 1, 2)]
        size, equations = gates(nvars, clauses, selector)
        instance = Encoding(kind, size, equations, strict=strict,
                            selector=nvars if selector else None)
        required = list(instance.required)
        forbidden = list(instance.forbidden)
        assert not forbidden or strict
        rows = direct_required_modes(required, forbidden, "strict", strict)
        pairs = {p for _, p, q in rows} | {q for _, p, q in rows}
        if selector:
            pairs.update(instance.weak)
            pairs.update(instance.strong)
        for bits in product((0, 1), repeat=nvars + int(selector)):
            found = False
            for aux in product((0, 1), repeat=size-2-len(bits)):
                desc = check_class(instance.witness(bits+aux), instance.n, kind)
                least = evaluate(desc, pairs)
                ok = all(satisfies(desc, least, op, p, q) for op, p, q in rows)
                values = (*bits, *aux, 0, 1)
                expected = all(((values[a] != values[b] and values[c] != values[d])
                                or values[a] == values[b] == values[c] == values[d])
                               for a, b, c, d in equations)
                assert ok == expected
                if selector:
                    u, v = instance.weak
                    assert least[u] in desc[least[v]] if bits[-1] else least[u] not in desc[least[v]]
                    assert satisfies(desc, least, "lt", *instance.strong) == bool(bits[-1])
                found |= ok
            assert found == (sum(bits) == 1)
    print("PASS: network gate formulas, auxiliary assignments and selector queries")


if __name__ == "__main__":
    search_check()
    reduction_check()
