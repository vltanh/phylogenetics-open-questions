"""Compare the bounded signature DP with exhaustive complete placements."""

from itertools import product

from solve import Instance, Placement, Switch, full_constraints, strict_order
from solve import signature_constraints, unrestricted_bounds


def brute(instance, cap):
    best = None
    complete_placements = 0
    nodes = instance.postorder
    for values in product(*(instance.candidate_placements(u, None) for u in nodes)):
        placement = dict(zip(nodes, values, strict=True))
        switched_arcs = []
        switch_targets = []
        for a, b in instance.paras_edges:
            source = placement[a]
            target = placement[b]
            if instance.loss(source, target) is not None:
                continue
            if source.endpoint:
                break
            choices = [
                Switch(source.edge, receiver, endpoint)
                for receiver in instance.host_edges
                for endpoint in (False, True)
                if instance.loss(Placement(receiver, endpoint), target) is not None
            ]
            switched_arcs.append((a, b))
            switch_targets.append(choices)
        else:
            if len(switched_arcs) > cap:
                continue
            for options in product(*switch_targets):
                sig = dict(zip(switched_arcs, options, strict=True))
                local = [instance.node_cost(node, placement[node],
                                            [placement[c] for c in instance.children[node]], sig)
                         for node in nodes]
                if None in local:
                    continue
                complete_placements += 1
                dates = strict_order(*full_constraints(instance.host_edges, instance.paras_edges,
                                                       sig, placement))
                if dates is not None:
                    cost = sum(local)
                    best = cost if best is None else min(best, cost)
    return best, complete_placements


def verify():
    # In both host DAGs the first arc is the stem. The second DAG has a
    # binary reticulation at h.
    tree = (("r", "u"), ("u", "v"), ("u", "x"), ("v", "y"), ("v", "z"))
    network = (("r", "u"), ("u", "v"), ("u", "w"), ("v", "x"), ("v", "h"),
               ("w", "y"), ("w", "h"), ("h", "z"))
    two = (("A", "b"), ("A", "c"))
    three = (("A", "B"), ("A", "b"), ("B", "c"), ("B", "d"))
    four = (("A", "B"), ("A", "C"), ("B", "b"), ("B", "c"), ("C", "d"), ("C", "e"))
    complete = 0
    evaluated = 0
    saw_endpoint = False
    for host, parasite, leaf_maps, budget in (
            (tree, two, [("x", "y"), ("z", "z")], 1),
            (tree, three, [("x", "y", "z"), ("z", "x", "x"), ("z", "y", "x")], 2),
            (network, three, [("x", "y", "z"), ("x", "x", "z"), ("z", "y", "x")], 2),
            (network, four, [("x", "y", "z", "x"), ("y", "x", "y", "z")], 2)):
        leaves = sorted({v for _, v in parasite} - {u for u, _ in parasite})
        for mapped in leaf_maps:
            instance = Instance(host, parasite, dict(zip(leaves, mapped, strict=True)),
                                costs=(0, 1, 1, 3))
            for cap in range(budget + 1):
                wanted, count = brute(instance, cap)
                result = instance.solve(cap)
                assert result is not None
                score, signature, placement, dates = result
                assert score == wanted
                vertices, strict, equal = full_constraints(host, parasite, signature, placement)
                assert all(dates[a] < dates[b] for a, b in strict)
                assert all(dates[a] == dates[b] for a, b in equal)
                assert all(0 < dates[v] <= len(vertices) for v in vertices)
                saw_endpoint |= any(sw.endpoint for sw in signature.values())
                complete += count
                evaluated += 1

    assert saw_endpoint

    depth = 1005
    comb = tuple((i, i + 1) for i in range(depth)) + tuple(
        (i, depth + 1 + i) for i in range(depth)
    )
    tips = dict.fromkeys(range(depth, 2 * depth + 1), "x")
    deep = Instance((("stem", "x"),), comb, tips, costs=(0, 1, 1, 3))
    assert deep.postorder[-1] == deep.root
    assert len(deep.postorder) == len(comb) + 1

    # Both signatures are separately schedulable, but jointly require
    # L < R2 < L. The switching parents are incomparable parasites.
    timing_host = (("r", "H"), ("H", "L"), ("H", "R"), ("L", "l0"), ("L", "l1"),
                   ("R", "R2"), ("R", "r0"), ("R2", "r1"), ("R2", "r2"))
    timing_parasite = (("root", "A"), ("root", "B"), ("A", "a"), ("A", "b"),
                       ("B", "c"), ("B", "d"))
    sig = {
        ("A", "a"): Switch(("L", "l0"), ("R", "R2"), False),
        ("B", "c"): Switch(("R2", "r1"), ("H", "L"), False),
    }
    assert all(strict_order(*signature_constraints(timing_host, timing_parasite, {k: v}))
               is not None for k, v in sig.items())
    assert strict_order(*signature_constraints(timing_host, timing_parasite, sig)) is None
    assert unrestricted_bounds(9, 1, 2, (0, 1, 1, 3)) == (6, 9)
    assert unrestricted_bounds(4, 1, 2, (0, 1, 1, 3)) == (4, 4)
    assert unrestricted_bounds(34, 4, 4, (0, 2, 3, 1)) == (29, 34)
    print(f"{evaluated} undated capped optima against {complete} complete candidate placements")


if __name__ == "__main__":
    verify()
