"""Check the two order formulas and the arc profile reconstruction."""

from collections import Counter, defaultdict
from itertools import product
import json


def paths_data(vertices, arcs, root):
    parents = {v: set() for v in vertices}
    children = {v: set() for v in vertices}
    for u, v in arcs:
        parents[v].add(u)
        children[u].add(v)
    pending = set(vertices)
    order = []
    while pending:
        ready = {v for v in pending if parents[v].isdisjoint(pending)}
        assert ready
        order.extend(ready)
        pending.difference_update(ready)
    assert order[0] == root
    assert all(parents[v] for v in order[1:])
    reachable = {}
    for v in reversed(order):
        reachable[v] = {v}.union(*(reachable[w] for w in children[v]))
    dominators = {root: {root}}
    for v in order[1:]:
        dominators[v] = {v} | set.intersection(*(dominators[w] for w in parents[v]))
    return parents, children, reachable, dominators


def verify(vertices, arcs, root, labels):
    parents, children, reachable, dominators = paths_data(vertices, arcs, root)
    assert labels == {v for v in vertices if not children[v]}
    profile = {
        v: (frozenset(x for x in labels if x in reachable[v]),
            frozenset(x for x in labels if v in dominators[x]))
        for v in vertices
    }
    classes = defaultdict(set)
    for v, key in profile.items():
        if key[1]:
            classes[key].add(v)

    root_class = profile[root]
    incoming_to_root_class = bool(classes[root_class] - {root})
    marks = {x: profile[x] for x in labels}
    reach_order = {}
    dom_order = {}
    for a, left in classes.items():
        ca, aa = a
        for b, right in classes.items():
            cb, ab = b
            reachable_between = {v in reachable[u] for u in left for v in right}
            domination_between = {u in dominators[v] for u in left for v in right}
            if a == b:
                for u, v in product(left, repeat=2):
                    assert u in reachable[v] or v in reachable[u]
                    assert (v in reachable[u]) == (u in dominators[v])
                    if v in reachable[u]:
                        assert all(profile[w] == a for w in reachable[u]
                                   if profile[w][1] and v in reachable[w])
                reach_order[a, b] = True
                dom_order[a, b] = True
            else:
                reach_order[a, b] = cb < ca or (cb == ca and ab < aa)
                dom_order[a, b] = ab < aa or (ab == aa and cb < ca)
                assert reachable_between == {reach_order[a, b]}
                assert domination_between == {dom_order[a, b]}

    ideals = Counter()
    for v, (descendants, strict) in profile.items():
        if not strict:
            ideal = frozenset(a for a in classes
                              if all(x in reachable[v] for x in labels
                                     if reach_order[a, marks[x]]))
            assert all(b in ideal for a in ideal for b in classes if reach_order[a, b])
            ideals[ideal] += len(parents[v])

    reconstructed = Counter()
    for a, members in classes.items():
        assert a[1]
        recovered = (frozenset(x for x in labels if reach_order[a, marks[x]]),
                     frozenset(x for x in labels if dom_order[a, marks[x]]))
        assert recovered == a
        weight = sum(len(parents[v]) for v in members)
        if a != root_class or incoming_to_root_class:
            assert weight
            reconstructed[recovered] = weight
        else:
            assert not weight
    for ideal, weight in ideals.items():
        reconstructed[frozenset(x for x in labels if marks[x] in ideal), frozenset()] = weight

    actual = Counter(profile[v] for u, v in arcs)
    assert reconstructed == actual
    return actual, profile, reachable, parents, children


def dags_of_size(n):
    vertex_options = [
        [tuple((u, v) for u in range(v) if mask & (1 << u))
         for mask in range(1, 1 << v)]
        for v in range(1, n)
    ]
    for choices in product(*vertex_options):
        yield tuple(arc for parent_set in choices for arc in parent_set)


def check_all(n):
    count = 0
    invisible = 0
    for arcs in dags_of_size(n):
        labels = set(range(n)) - {u for u, v in arcs}
        _, profiles, *_ = verify(range(n), arcs, 0, labels)
        invisible += not all(strict for _, strict in profiles.values())
        count += 1
    return {"vertices": n, "dags": count, "with_invisible_vertices": invisible}


def counterexamples():
    binary_arcs = [
        ("r", "x"), ("r", "y"), ("x", "p"), ("y", "q"),
        ("p", "a"), ("p", "g"), ("q", "b"), ("q", "g"),
        ("g", "z"), ("z", "u"), ("z", "v"), ("u", "c"), ("u", "h"),
        ("v", "d"), ("v", "k"), ("h", "e"), ("k", "f"),
    ]
    binary_output = []
    for added in ([("x", "h"), ("y", "k")], [("x", "k"), ("y", "h")]):
        arcs = binary_arcs + added
        vertices = {v for arc in arcs for v in arc}
        output = verify(vertices, arcs, "r", set("abcdef"))
        _, profiles, _, parents, children = output
        assert all(strict for _, strict in profiles.values())
        for v in vertices:
            if len(parents[v]) == 2:
                assert len(children[v]) == 1
            else:
                assert len(children[v]) in (0, 2)
            assert len(parents[v]) <= 2
            assert not children[v] or any(len(parents[w]) == 1 for w in children[v])
        assert [v for v in children["r"] if "a" in profiles[v][0]] == ["x"]
        assert parents["e"] == {"h"}
        binary_output.append(output)
    assert binary_output[0][:3] == binary_output[1][:3]
    assert ("h" in binary_output[0][-1]["x"]) != ("h" in binary_output[1][-1]["x"])

    invisible_arcs = [
        (v, w) for v in "ijl" for w in "hk"
    ] + [("h", "a"), ("k", "b"), ("r", "i"), ("r", "l")]
    invisible_output = []
    for to_j in [("r", "j"), ("i", "j")]:
        invisible_output.append(verify("rijlhkab", invisible_arcs + [to_j], "r", set("ab")))
    assert invisible_output[0][:2] == invisible_output[1][:2]
    assert all(not invisible_output[0][1][v][1] for v in "ijl")
    assert "j" not in invisible_output[0][2]["i"]
    assert "j" in invisible_output[1][2]["i"]
    return {"binary_tree_child_switch": True, "invisible_order_change": True}


if __name__ == "__main__":
    print(json.dumps({"all_topologically_ordered_dags": [check_all(n) for n in range(1, 7)],
                      "counterexamples": counterexamples()}, indent=2))
