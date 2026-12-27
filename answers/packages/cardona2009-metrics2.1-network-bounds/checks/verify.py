"""Check the binary construction, the bounds and the source expansions."""

from argparse import ArgumentParser
from itertools import permutations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")


def add_arc(arcs, parent, child):
    arcs.setdefault(parent, set()).add(child)
    arcs.setdefault(child, set())


def binary_family(n):
    arcs = {"root": set()}
    add_arc(arcs, "root", ("a", 3))
    add_arc(arcs, "root", ("b", 3))
    for k in range(3, n + 1):
        a, b, h = ("a", k), ("b", k), ("h", k)
        add_arc(arcs, a, h)
        add_arc(arcs, b, h)
        add_arc(arcs, b, k - 1)
        add_arc(arcs, a, ("a", k + 1) if k < n else 1)
        add_arc(arcs, h, ("b", k + 1) if k < n else n)
    return arcs


def parents_of(arcs):
    parents = {v: set() for v in arcs}
    for v, children in arcs.items():
        for child in children:
            parents[child].add(v)
    return parents


def temporal_order(parents):
    """Sort a DAG and check that contracting all hybrid arcs preserves tree arcs."""
    classes = {v: v for v in parents}
    for v, incoming in parents.items():
        if len(incoming) > 1:
            joined = {classes[u] for u in (*incoming, v)}
            new_class = classes[v]
            for u, old_class in classes.items():
                if old_class in joined:
                    classes[u] = new_class
    tree_parents = {cls: set() for cls in classes.values()}
    for v, incoming in parents.items():
        if len(incoming) == 1:
            (u,) = incoming
            tree_parents[classes[v]].add(classes[u])
    return toposort(tree_parents)


def toposort(parents):
    pending = set(parents)
    ordered = []
    while pending:
        ready = {v for v in pending if parents[v].isdisjoint(pending)}
        if not ready:
            raise ValueError("Cycle")
        ordered.extend(ready)
        pending.difference_update(ready)
    return ordered


def network_data(arcs, n):
    parents = parents_of(arcs)
    assert [v for v in arcs if not parents[v]] == ["root"]
    leaves = set(range(1, n + 1))
    assert {v for v in arcs if not arcs[v]} == leaves
    for v, children in arcs.items():
        if len(parents[v]) >= 2:
            assert len(children) == 1
        else:
            assert len(children) != 1
        assert not children or any(len(parents[c]) == 1 for c in children)
    temporal_order(parents)
    order = toposort(parents)
    shortest = {}
    for v in reversed(order):
        shortest[v] = {v: 0}
        for c in arcs[v]:
            for w, suffix in shortest[c].items():
                shortest[v][w] = min(shortest[v].get(w, float("inf")), suffix + 1)
    longest = {}
    common_to_paths = {}
    for v in order:
        if parents[v]:
            longest[v] = 1 + max(longest[p] for p in parents[v])
            common_to_paths[v] = {v} | set.intersection(
                *(common_to_paths[p] for p in parents[v])
            )
        else:
            longest[v] = 0
            common_to_paths[v] = {v}
    pairs = tuple((i, j) for i in range(1, n + 1) for j in range(1, n + 1) if i != j)
    profile = {}
    for i, j in pairs:
        eligible = [
            v for v in common_to_paths[i] | common_to_paths[j]
            if i in shortest[v] and j in shortest[v]
        ]
        (lcsa,) = [v for v in eligible if all(v in shortest[u] for u in eligible)]
        profile[i, j] = shortest[lcsa][i]
    return profile, sorted(longest[i] for i in leaves)


def expected_split(n, i, j):
    if i == 1:
        return n - j + 1
    if j == 1:
        return 2 if i in (2, n) else 3
    if i < j:
        return 1
    return 2 * (i - j) + 1 - (i == n)


def family_bound(n):
    m = n - 1
    return 2 * (m**3 - m) // 3 - 2 * (m - 1) + m**2 // 2


def universal_bound(n):
    return (n - 1) * (n * (2 * n - 4) - (n - 1) ** 2 // 4)


def refined_bound(n):
    m = n - 1
    squares = sum(max(8*m - 3*max(5*max(r-1, 0)-m, 0), 0)**2 for r in range(n))
    return (n*(m*(300*(n-2) + 60*m) + 128*m*m) - 2*squares) // 300


def capacity(n):
    return [n - 1, n - 1] + [n + j - 3 for j in range(3, n + 1)]


def verify_family(n):
    arcs = binary_family(n)
    profile, depths = network_data(arcs, n)
    assert all(len(incoming) <= 2 for incoming in parents_of(arcs).values())
    assert all(len(children) <= 2 for children in arcs.values())
    assert profile == {key: expected_split(n, *key) for key in profile}
    assert all(actual <= maximum for actual, maximum in zip(depths, capacity(n)))

    def compare(relabelling):
        return sum(abs(value - profile[relabelling[i - 1], relabelling[j - 1]])
                   for (i, j), value in profile.items())

    checked = 0
    exact = 0
    for order in permutations(range(2, n + 1)):
        checked += 1
        exact = max(exact, compare((1, *order)))
    assert exact == compare((1, *range(n, 1, -1))) == family_bound(n)
    assert exact <= min(refined_bound(n), universal_bound(n))
    return {"leaves": n, "core_permutations": checked, "family_diameter": exact,
            "depth_bound": universal_bound(n), "refined_bound": refined_bound(n)}


def extend_labels(arcs, selected, n):
    rename = {i: ("parent", n, i) for i in selected}
    result = {
        rename.get(v, v): {rename.get(c, c) for c in children}
        for v, children in arcs.items()
    }
    for i, v in rename.items():
        add_arc(result, v, i)
    return result, rename


def all_parent_diameter_four():
    n = 4
    arcs = {"root": {1, 2}, 1: set(), 2: set()}
    for k in range(3, n + 1):
        arcs, rename = extend_labels(arcs, range(1, k), k)
        hybrid = ("hybrid", k)
        for v in rename.values():
            add_arc(arcs, v, hybrid)
        add_arc(arcs, hybrid, k)
    profile, depths = network_data(arcs, n)
    assert depths == capacity(n)
    diameter = max(
        sum(abs(value - profile[order[i - 1], order[j - 1]])
            for (i, j), value in profile.items())
        for order in permutations(range(1, n + 1))
    )
    assert diameter == 14
    return diameter


def expansions(arcs, n):
    """One-leaf expansions on the labels 1..n with newly introduced leaf n."""
    parents = parents_of(arcs)
    old = tuple(range(1, n))
    for i in old:
        (p,) = parents[i]
        if len(arcs[p]) >= 2:
            result, _ = extend_labels(arcs, (), n)
            add_arc(result, p, n)
            yield result
        result, rename = extend_labels(arcs, (i,), n)
        add_arc(result, rename[i], n)
        yield result
    for choices in product((0, 1, 2), repeat=n - 1):
        extending = [i for i, c in zip(old, choices) if c == 1]
        using_parent = [next(iter(parents[i])) for i, c in zip(old, choices) if c == 2]
        if any(len(arcs[v]) < 2 for v in using_parent):
            continue
        if len(set(using_parent)) != len(using_parent):
            continue
        if len(extending) + len(using_parent) < 2:
            continue
        result, rename = extend_labels(arcs, extending, n)
        hybrid = ("hybrid", n)
        for v in (*rename.values(), *using_parent):
            add_arc(result, v, hybrid)
        add_arc(result, hybrid, n)
        try:
            temporal_order(parents_of(result))
        except ValueError:
            continue
        yield result


def all_small_networks():
    networks = [{"root": {1, 2}, 1: set(), 2: set()}]
    output = []
    for n in (3, 4):
        next_networks = {}
        for arcs in networks:
            for expanded in expansions(arcs, n):
                profile, depths = network_data(expanded, n)
                assert all(x <= c for x, c in zip(depths, capacity(n)))
                for order in permutations(range(1, n + 1)):
                    key = tuple(profile[order[i - 1], order[j - 1]]
                                for i in range(1, n + 1) for j in range(1, n + 1) if i != j)
                    if key not in next_networks:
                        replace = {v: i for i, v in enumerate(order, 1)}
                        next_networks[key] = {replace.get(v, v): {replace.get(c, c) for c in edges}
                                              for v, edges in expanded.items()}
        networks = list(next_networks.values())
        diameter = max(sum(abs(x - y) for x, y in zip(a, b))
                       for a in next_networks for b in next_networks)
        assert family_bound(n) <= diameter <= min(universal_bound(n), refined_bound(n))
        assert diameter == {3: 6, 4: 20}[n]
        output.append({"leaves": n, "labelled_networks": len(networks), "diameter": diameter})
    return output


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the stored results")
    results = {"family": [verify_family(n) for n in range(3, 10)],
               "all_parent_diameter_four": all_parent_diameter_four(),
               "all_small_networks": all_small_networks()}
    if parser.parse_args().check:
        assert results == json.loads(Path(__file__).with_name("results.json").read_text())
        print("Family and labelled network checks agree.")
    else:
        print(json.dumps(results, indent=2))
