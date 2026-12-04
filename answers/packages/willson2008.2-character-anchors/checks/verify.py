"""Enumerate small source-model networks and verify the observable certificates."""

from collections import defaultdict
from itertools import combinations
from random import Random

from solve import exact_attachments, observed_calls


def power(items):
    return (set(items[j] for j in range(len(items)) if mask & (1 << j))
            for mask in range(1 << len(items)))


def network(vertices, arcs):
    parents = {v: set() for v in vertices}
    children = {v: set() for v in vertices}
    for u, v in arcs:
        parents[v].add(u)
        children[u].add(v)
    return parents, children


def reach(children, start):
    seen, rest = {start}, [start]
    while rest:
        v = rest.pop()
        for w in children[v] - seen:
            seen.add(w)
            rest.append(w)
    return seen


def normal_reach(parents, children, start):
    seen, rest = {start}, [start]
    while rest:
        v = rest.pop()
        for w in children[v] - seen:
            if len(parents[w]) == 1:
                seen.add(w)
                rest.append(w)
    return seen


def valid(vertices, arcs, X, root):
    parents, children = network(vertices, arcs)
    if not all(v in reach(children, root) for v in vertices):
        return False
    if any(u in reach(children, v) for u, v in arcs):
        return False
    if any(any(parent != u and u in reach(children, parent) for u in parents[v])
           for v in vertices for parent in parents[v]):
        return False
    if len(parents[root]) or any(len(ps) > 2 for ps in parents.values()):
        return False
    if (root not in X or not all(v in X for v in vertices if len(children[v]) <= 1)
            or not all(normal_reach(parents, children, v) & X for v in vertices)):
        return False
    return True


def valid_character(parents, root, origin, supported):
    """Check SH1–SH5 directly for one independently chosen origin and carrier set."""
    if root in supported or origin not in supported or origin == root:
        return False
    for v, ancestors in parents.items():
        inherited = any(a in supported for a in ancestors)
        if len(ancestors) <= 1:
            if (v in supported) != (v == origin or inherited):
                return False
        else:
            if v in supported and not (v == origin or inherited):
                return False
            if origin in ancestors and v not in supported:
                return False
    return True


def possible_sites(V, parents, root):
    return {o: [frozenset(s) for s in power(sorted(V - {root}))
                if valid_character(parents, root, o, s)] for o in V - {root}}


def verify_source_small():
    rng = Random(86123)
    totals = defaultdict(int)
    for n in range(2, 7):
        V = set(range(n))
        full = list(combinations(range(n), 2))
        for arcs in power(full):
            parents, children = network(V, arcs)
            base = {0, *(v for v in V if len(children[v]) <= 1)}
            if not valid(V, arcs, V, 0):
                continue
            patterns = possible_sites(V, parents, 0)
            for extra in power(sorted(V - base)):
                X = base | extra
                if not valid(V, arcs, X, 0):
                    continue
                totals["base samples"] += 1
                leaf = {v for v in X - {0} if not children[v]}
                for o, cases in patterns.items():
                    for pattern in cases:
                        carriers = pattern & X
                        if len(carriers) == 1:
                            assert carriers == {o} and not children[o]
                        for x in leaf & carriers:
                            if len(parents[x]) == 2 and len(carriers) == 2:
                                a = next(iter(carriers - {x}))
                                assert o in parents[x]
                                assert a in normal_reach(parents, children, o)
                                if parents[x] <= X:
                                    assert a == o
                                totals["pair anchors"] += 1
                        totals["source patterns"] += 1
                gen = {v: [] for v in V}
                for o, cases in patterns.items():
                    chosen = rng.choice(cases)
                    for v in chosen:
                        gen[v].append(f"site-{o}")
                observed = {v: gen[v] for v in X}
                for x in leaf:
                    if not parents[x] <= X:
                        continue
                    actual = sorted(parents[x])
                    result = observed_calls(observed, x, sorted(X - {x}))
                    assert set(result["forced_parent_labels_under_pool_promise"]) <= parents[x]
                    if len(actual) == 1:
                        assert actual[0] in result["normal_candidates"]
                    elif len(actual) == 2:
                        assert tuple(actual) in result["hybrid_candidates"]
                    totals["terminal candidate lists"] += 1
    return totals


def exact_test_cases():
    V = {"r", "a", "b", "c", "d"}
    arcs = [("r", "a"), ("r", "b"), ("a", "c"), ("b", "c"), ("c", "d")]
    parent, _ = network(V, arcs)
    gen = {
        "r": [],
        "a": ["alpha"],
        "b": ["beta"],
        "c": ["alpha", "beta", "gamma"],
        "d": ["alpha", "beta", "gamma", "delta"],
    }
    old_origins = {"alpha": "a", "beta": "b", "gamma": "c", "delta": "d"}
    assert valid(V, arcs, V, "r")
    assert all(valid_character(parent, "r", origin, {v for v in V if site in gen[v]})
               for site, origin in old_origins.items())

    def expected(site_set):
        ans_single, ans_hybrid = [], []
        for parent_set in combinations(sorted(V), 1):
            check(parent_set, site_set, ans_single, ans_hybrid)
        for parent_set in combinations(sorted(V), 2):
            check(parent_set, site_set, ans_single, ans_hybrid)
        return ans_single, ans_hybrid

    def check(attach, site_set, ans_single, ans_hybrid):
        new_arcs = arcs + [(p, "x") for p in attach]
        nv = V | {"x"}
        if not valid(nv, new_arcs, nv, "r") or (len(attach) == 1 and "new" not in site_set):
            return
        np, _ = network(nv, new_arcs)
        sources = {**old_origins, **({"new": "x"} if "new" in site_set else {})}
        data = {**gen, "x": site_set}
        if all(valid_character(np, "r", o, {v for v in nv if site in data[v]})
               for site, o in sources.items()):
            (ans_single if len(attach) == 1 else ans_hybrid).append(
                attach[0] if len(attach) == 1 else attach
            )

    cases = 0
    for site_set in power([*old_origins, "new"]):
        actual = exact_attachments(gen, arcs, "x", sorted(site_set))
        assert (actual["normal_candidates"], actual["hybrid_candidates"]) == expected(site_set)
        cases += 1
    return cases


def ambiguous_anchors():
    base = {"r", "p", "q", "s", "x", "y", "w"}
    V = base | {"u"}
    shared = [("r", "s"), ("s", "u"), ("s", "q"), ("s", "w"), ("u", "p"), ("q", "x"), ("w", "y")]
    arcs1 = shared + [("p", "x"), ("u", "y")]
    arcs2 = shared + [("p", "y"), ("u", "x")]
    gen = {
        "r": [],
        "s": ["rho"],
        "p": ["rho", "alpha", "delta"],
        "q": ["rho", "beta"],
        "w": ["rho", "gamma"],
        "x": ["alpha", "beta"],
        "y": ["delta", "gamma"],
    }
    for arcs, inherited, rooted, present in [
        (arcs1, "delta", "alpha", {"p", "q"}),
        (arcs2, "alpha", "delta", {"u", "q"}),
    ]:
        assert valid(V, arcs, base, "r")
        parents, _ = network(V, arcs)
        assert parents["x"] == present
        states = {**gen, "u": ["rho", inherited]}
        source = {"rho": "s", "beta": "q", "gamma": "w", inherited: "u", rooted: "p"}
        assert all(valid_character(parents, "r", o, {v for v in V if site in states[v]})
                   for site, o in source.items())
        later = ("p", "q") if inherited == "delta" else ("p", "w")
        times = {"r": 0, "s": 1, "u": 2, "q": 2, "w": 2, "x": 4, "y": 4}
        times.update({v: 3 for v in later})
        assert all(times[a] < times[b] for a, b in arcs)
        _, children = network(V, arcs)
        for h in ("x", "y"):
            assert all("rho" in states[parent] for parent in parents[h])
            assert "rho" not in states[h]
            assert len({times[parent] for parent in parents[h]}) == 1
            for parent in parents[h]:
                assert len(parents[parent]) == 1
                assert all(len(parents[c]) == 1 for c in children[parent] - {h})
    calls = observed_calls(gen, "x")
    assert calls["pair_support_neighbors"] == ["p", "q"]
    assert calls["private_sites"] == []
    print("Same table supports both a sampled parent and a hidden-parent anchor.")


if __name__ == "__main__":
    for label, count in verify_source_small().items():
        print(label, count)
    print("Exact known-backbone insertion comparisons", exact_test_cases())
    ambiguous_anchors()
