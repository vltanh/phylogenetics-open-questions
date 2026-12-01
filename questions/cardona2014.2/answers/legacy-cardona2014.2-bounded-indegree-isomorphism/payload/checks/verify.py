#!/usr/bin/env python3
"""Independent literal permutation oracle against every stage of the reduction."""
import json
import random
from itertools import combinations, permutations
from port_reduction import automorphisms, isomorphisms, preserves


def literal_group(arcs, vertices, anchors, initial):
    vertices = tuple(sorted(vertices))
    allowed = set(initial)
    anchors = tuple(sorted(anchors))
    free = tuple(v for v in vertices if v not in anchors)
    out = set()
    for anchor_image in allowed:
        for free_image in permutations(free):
            f = dict(zip(anchors, anchor_image)) | dict(zip(free, free_image))
            if preserves(arcs, vertices, f):
                out.add(tuple(f[v] for v in vertices))
    return out


def sinks(n, arcs):
    return tuple(v for v in range(n) if not any(u == v for u, _ in arcs))


def independent_isomorphic(n, e, labels, f, labels2):
    for p in permutations(range(n)):
        if any(labels2.get(p[v]) != label for v, label in labels.items()):
            continue
        if {(p[u], p[v]) for u, v in e} == set(f):
            return True
    return False


def main():
    counts = {"dag_inputs": 0, "stage_comparisons": 0,
              "port_lifts": 0, "target_quotients": 0, "isomorphism_pairs": 0,
              "cyclic_inputs": 0}
    census = {}
    for n in range(1, 6):
        pairs = tuple(combinations(range(n), 2))
        census[n] = []
        for mask in range(1 << len(pairs)):
            e = frozenset(x for j, x in enumerate(pairs) if mask >> j & 1)
            a = sinks(n, e)
            def audit(vertices, group):
                expected = literal_group(e, vertices, a, (a,))
                assert set(group) == expected, (n, mask, vertices, group, expected)
                counts["stage_comparisons"] += 1
            group, history = automorphisms(n, e, a, inspect=audit)
            counts["dag_inputs"] += 1
            counts["port_lifts"] += sum(h["preimages"] for h in history)
            counts["target_quotients"] += sum(h["quotients"] for h in history)
            census[n].append((e, {v: j for j, v in enumerate(a)}))
    rng = random.Random(2014254279)
    for n in range(1, 6):
        for _ in range(60):
            e, labels = rng.choice(census[n])
            f, labels2 = rng.choice(census[n])
            actual = isomorphisms(n, e, labels, n, f, labels2)
            expected = independent_isomorphic(n, e, labels, f, labels2)
            assert (actual is not None) == expected
            counts["isomorphism_pairs"] += 1
            perm = list(range(n))
            rng.shuffle(perm)
            f = {(perm[u], perm[v]) for u, v in e}
            labels2 = {perm[v]: label for v, label in labels.items()}
            actual = isomorphisms(n, e, labels, n, f, labels2)
            assert actual is not None
            counts["isomorphism_pairs"] += 1
    # General reachable anchored digraphs, including same-layer arcs and cycles.
    for n in range(2, 7):
        for _ in range(30):
            e = {(v, v - 1) for v in range(1, n)}
            for v in range(n):
                for w in range(n):
                    if v != w and rng.random() < .22:
                        e.add((v, w))
            a = (0,)
            def audit(vertices, group):
                assert set(group) == literal_group(e, vertices, a, (a,))
                counts["stage_comparisons"] += 1
            automorphisms(n, e, a, inspect=audit)
            counts["cyclic_inputs"] += 1
    # Unbounded outdegree and disconnected components do not break the theorem.
    n = 1001
    e = {(0, v) for v in range(1, n)}
    group, history = automorphisms(n, e, tuple(range(1, n)))
    assert group == (tuple(range(n)),)
    counts["star_leaves"] = n - 1
    counts["star_indegree"] = 1
    try:
        automorphisms(3, {(1, 2), (2, 1)}, (0,))
        raise AssertionError("uncovered cyclic component accepted")
    except ValueError:
        counts["uncovered_component_rejected"] = 1
    print(json.dumps(counts, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
