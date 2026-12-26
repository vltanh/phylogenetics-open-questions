#!/usr/bin/env python3
"""Independent finite tests of the aggregate recurrence and output identity.

These are evidence for the executable; they are not a proof of the unrestricted
theorems. The brute-force specification examines complete cell maps and checks
every strict ancestor pair. Its loss check explicitly counts unused branches.
"""
from collections import Counter
from itertools import product
import json
import random
from hard_reconciliation import Instance, compatible, prefix, rank


def explicit_losses(inst, a):
    marks = set()
    for u, children in inst.gchildren.items():
        if children and not a[u][1]:
            used = set(inst.branches[u, a[u][0]])
            for w in inst.children[a[u][0]]:
                if w not in used:
                    marks.add(("event", u, w))
        for h in children:
            top, bottom = a[u], a[h]
            for p, daughters in inst.children.items():
                if (prefix(top[0], p) and (top[0] != p or top[1]) and
                        prefix(p, bottom[0]) and p != bottom[0]):
                    path_daughter = bottom[0][:len(p) + 1]
                    for w in daughters:
                        if w != path_daughter:
                            marks.add(("edge", u, h, w))
    return len(marks)


def run():
    trees = [
        ("A", ["A", "A"]),
        (["A", "B"], ["A", "B"]),
        (["A", "B"], [["A", "A"], "B"]),
        (["A", "B"], [["A", "B"], ["A", "B"]]),
        (["A", "B", "C"], ["A", "B", "C"]),
        (["A", "B", "C"], ["A", "B"]),
        (["A", "B", "C"], [["A", "B"], "C"]),
        (["A", "B", "C"], ["A", "A", "B"]),
        (["A", "B", "C", "D"], ["A", "B", "C"]),
        (["A", "B", "C", "D"], [["A", "B"], ["C", "D"]]),
        ([["A", "B", "C"], "D"], ["A", "B", "D"]),
        ([["A", "B", "C"], "D"], [["A", "B", "C"], "D"]),
        ([["A", "B", "C"], "D"], [["A", "A"], "D"]),
        ([["A", "B", "C"], "D"], [["A", "C"], ["A", "B"]]),
        ([["A", "B"], ["C", "D"], "E"], [["A", "B"], ["C", "D"], "E"]),
        ([["A", "B"], ["C", "D"], "E"], [["A", "A"], "C", "E"]),
        ([[["A", "B", "C"], "D"], "E"], [["A", "A"], ["A", "C"]]),
        ([[["A", "B", "C"], "D"], "E"], ["A", "A"]),
    ]
    # Exhaust every 2-, 3- and 4-leaf gene labelling on a hard 3-star, for
    # representative binary and nonbinary shapes. Repeated labels are retained.
    for labels in product("ABC", repeat=2):
        trees.append((["A", "B", "C"], list(labels)))
    for labels in product("ABC", repeat=3):
        trees.append((["A", "B", "C"], list(labels)))
        trees.append((["A", "B", "C"], [list(labels[:2]), labels[2]]))
    for labels in product("ABC", repeat=4):
        trees.append((["A", "B", "C"], [list(labels[:2]), list(labels[2:])]))
        trees.append((["A", "B", "C"], [list(labels[:2]), labels[2], labels[3]]))
    stats = Counter()
    rng = random.Random(20261129)
    for s, g in trees:
        for stem, pin in product((False, True), repeat=2):
            inst = Instance(s, g, stem=stem, pin_root=pin)
            dp = inst.profile()
            brute, solutions = inst.brute_force()
            assert dp == brute, (s, g, stem, pin, dp, brute)
            generated = list(inst.enumerate())
            assert len(generated) == len(set(generated)), "duplicate grammar output"
            assert set(generated) == solutions, (s, g, stem, pin)
            for a in solutions:
                assert explicit_losses(inst, a) == inst.cost(a)[1]
                for u, cs in inst.gchildren.items():
                    if cs and not a[u][1]:
                        branches = [a[h][0][:len(a[u][0]) + 1] for h in cs]
                        assert len(set(branches)) == len(cs), "species daughter collision"
                for u, cs in inst.gchildren.items():
                    for h in cs:
                        by_rank = rank(a[u]) < rank(a[h]) or (rank(a[u]) == rank(a[h]) and a[u][1])
                        assert by_rank == compatible(a[u], a[h])
            # Closure checks retain the concrete cells, not just a relaxed rank map.
            if len(solutions) <= 500:
                for a, b in product(solutions, repeat=2):
                    lower = tuple(min((c, d), key=rank) for c, d in zip(a, b))
                    upper = tuple(max((c, d), key=rank) for c, d in zip(a, b))
                    assert lower in solutions and upper in solutions
                    stats["lattice_pairs"] += 1
            if solutions:
                for _ in range(3):
                    assert inst.sample(rng) in solutions
                    stats["valid_samples"] += 1
            stats["instances"] += 1
            stats["maps"] += len(solutions)
            stats["nonzero_profiles"] += len(dp)

    # The binary-tree local test would incorrectly permit this hard event.
    bad = Instance([["A", "B", "C"], "D"], ["A", "B", "D"])
    p = bad.lca[bad.root]
    assert all(bad.lca[h] != p for h in bad.gchildren[bad.root])
    assert bad.branches[bad.root, p] is None
    assert not bad.profile()
    # A hard 4-way speciation retaining only three gene children incurs one loss.
    demo = Instance(["A", "B", "C", "D"], ["A", "B", "C"], pin_root=True)
    assert demo.profile() == Counter({(0, 1): 1})
    print(json.dumps(dict(stats), indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
