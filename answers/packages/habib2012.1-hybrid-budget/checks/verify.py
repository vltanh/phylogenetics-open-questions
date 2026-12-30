"""Synthetic checks of the witnesses and optimum-preserving preprocessing."""

import json
from pathlib import Path
from itertools import combinations, permutations, product

from solve import exact, networks, solve
from witnesses import (
    Network, lift, macro_profile, module_network, optimal_modules, pairing, reduction,
    reduction_steps, tree_network, triplet, universal,
)


def trees(values):
    if len(values) == 1:
        yield values[0]
        return
    first, *rest = values
    for size in range(len(rest)):
        for sub in combinations(rest, size):
            left = (first, *sub)
            right = tuple(x for x in rest if x not in sub)
            for a, b in product(trees(left), trees(right)):
                yield a, b


def cherries(tree):
    if isinstance(tree, int):
        return 0
    a, b = tree
    return int(isinstance(a, int) and isinstance(b, int)) + cherries(a) + cherries(b)


def check_sharing():
    for cap, macro in [(4, ((0, 2), 1)), (5, (((2, 3), 0), 1)),
                       (4, ((0, 1), (2, 3))), (4, ((0, (1, 2)), (3, (4, 5)))),
                       (5, ((0, (1, (2, 3))), (((7, 6), 5), 4)))]:
        graph = optimal_modules(macro, cap)
        graph.check()
        m = len(graph.labels) // 3
        assert graph.hybrid_count() == m + (m + cap - 2) // (cap - 1)
        assert graph.level() <= cap
        assert macro_profile(macro) <= graph.displays()


def check_macro_profiles():
    for m in range(1, 5):
        for macro in trees(tuple(range(m))):
            target = macro_profile(macro)
            separated = module_network(macro, False)
            assert separated.displays() == target
            assert separated.level() == 2 and separated.hybrid_count() == 2 * m
            shared = module_network(macro, True)
            assert target <= shared.displays()
            assert shared.level() == (3 if cherries(macro) else 2)
            assert shared.hybrid_count() == 2 * m - cherries(macro)


def one_hybrid_networks(tree):
    original = tree_network(tree)
    root = original.check()
    base = sorted(original.arcs)

    for recipient, donor in product(base, [*base, (None, root)]):
        if recipient == donor:
            continue
        net = Network(set(original.arcs), dict(original.labels), original.size)
        h, v = net.vertex(), net.vertex()
        a, b = recipient
        s, t = donor
        if s is not None:
            net.arcs.remove(donor)
            net.arcs.add((s, v))
        net.arcs.remove(recipient)
        net.arcs.update(((a, h), (h, b), (v, h), (v, t)))
        try:
            net.check()
        except AssertionError:
            continue
        assert net.hybrid_count() == net.level() == 1
        yield net


def core_oracles():
    oracles = {}
    for n in range(1, 5):
        values = tuple(range(n))
        plain = [tree_network(t).displays() for t in trees(values)]
        retic = [net.displays() for t in trees(values) for net in one_hybrid_networks(t)]
        oracles[values] = (plain, [*plain, *retic])
    return oracles


def canonical_profile(table, taxa):
    return len(taxa), min(
        tuple(sorted(triplet(*(labels[x] for x in t)) for t in table))
        for order in permutations(taxa)
        for labels in [dict(zip(order, range(len(taxa))))]
    )


def normal_forms(table, taxa):
    options = list(reduction_steps(table, taxa))
    if not options:
        return {canonical_profile(table, taxa)}
    return set.union(*(normal_forms(small, rest) for small, rest, _ in options))


def check_reduction():
    taxa = tuple(range(4))
    cells = [(triplet(a, b, c), triplet(a, c, b), triplet(b, c, a))
             for a, b, c in combinations(taxa, 3)]
    options = [[set(s) for size in range(1, 4) for s in combinations(cell, size)]
               for cell in cells]
    oracles = core_oracles()
    for choices in product(*options):
        table = set.union(*choices)
        small, remaining, steps = reduction(table, taxa)
        assert normal_forms(table, frozenset(taxa)) == {canonical_profile(small, remaining)}
        if not steps:
            continue
        order = sorted(remaining)
        labels = {x: i for i, x in enumerate(order)}
        canonical = {triplet(*(labels[x] for x in t)) for t in small}
        for k in (0, 1):
            full_ok = any(table <= p for p in oracles[taxa][k])
            core_ok = any(canonical <= p for p in oracles[tuple(range(len(order)))][k])
            assert full_ok == core_ok, (table, small, k)
        for binary in trees(tuple(order)):
            net = tree_network(binary)
            if small <= net.displays():
                lifted_net = lift(net, steps)
                assert table <= lifted_net.displays()
                assert lifted_net.level() == lifted_net.hybrid_count() == 0


def check_pairings():
    for m in range(1, 5):
        for macro in trees(tuple(range(m))):
            target = macro_profile(macro)
            paired = optimal_modules(macro, 3)
            assert paired.hybrid_count() == m + (m + 1) // 2
            assert paired.size == 6 * m + 2 * paired.hybrid_count() - 1
            assert paired.level() == (3 if m > 1 else 2)
            assert target <= paired.displays()
            taxa = set(range(3 * m))
            assert not list(reduction_steps(target, taxa))
            pairs, unmatched = pairing(macro)
            assert 2 * len(pairs) + int(unmatched is not None) == m
            assert len(pairs) >= cherries(macro)
    for macro in [((((0, 1), 2), 3), 4), (((0, 1), 2), ((3, 4), 5))]:
        target = macro_profile(macro)
        m = len({x for row in target for x in row}) // 3
        paired = optimal_modules(macro, 3)
        assert paired.level() == 3
        assert paired.hybrid_count() == m + (m + 1) // 2 < 2 * m - cherries(macro)
        assert target <= paired.displays()


def check_universal():
    for n in range(1, 9):
        labels = [5 + 7 * i for i in range(n)]
        network = universal(labels)
        all_resolutions = {triplet(*t) for t in permutations(labels, 3)}
        assert network.displays() == all_resolutions
        assert network.hybrid_count() == n - 1
        assert network.level() == n - 1
        assert network.size == 4 * n - 3
        if n >= 3:
            assert exact(all_resolutions, labels, n - 2) is None
            assert exact(all_resolutions, labels, n - 1).displays() == all_resolutions


def check_search():
    taxa = [0, 1, 2]
    triples = sorted({triplet(*t) for t in permutations(taxa, 3)})
    for rank in range(3):
        displayed = set()
        for net in networks(taxa, rank):
            assert net.check() == 0
            assert net.hybrid_count() == rank
            assert net.size == 2 * (len(taxa) + rank) - 1
            if net.level() <= rank:
                displayed.add(frozenset(net.displays()))
                if rank == 2 and frozenset(triples) in displayed:
                    break
        if rank == 0:
            assert displayed == {frozenset(tree_network(t).displays()) for t in trees(taxa)}
        if rank == 1:
            oracle = {frozenset(g.displays()) for t in trees(taxa) for g in one_hybrid_networks(t)}
            assert oracle == displayed
        assert max(map(len, displayed)) == rank + 1
    for j in range(1, 4):
        for rows in combinations(triples, j):
            for k in range(3):
                result = exact(set(rows), taxa, k)
                assert (result is None) == (k < j - 1)
                if result is not None:
                    assert set(rows) <= result.displays()
                    assert result.hybrid_count() == result.level() == j - 1
    test_dir = Path(__file__).resolve().parent
    for sample in ("dense", "macro"):
        raw = json.loads((test_dir / (sample + ".json")).read_text())
        response = solve(raw)
        assert response["status"] == "optimal"
        assert response["hybrids"] == (1 if sample == "dense" else 6)
        labels = dict(response["labels"])
        arcs = set(response["arcs"])
        size = max(x for edge in arcs for x in edge) + 1
        witness = Network(arcs, labels, size)
        required = (set(map(tuple, raw["triplets"])) if sample == "dense"
                    else macro_profile(raw["macro"]))
        assert witness.check() == response["root"]
        assert witness.level() == response["level"] <= raw["cap"]
        assert required <= witness.displays()
    for case in [
        {"taxa": [1, 2, 3], "triplets": [], "cap": 1},
        {"taxa": [1, 2, 3], "triplets": [[1, 1, 3]], "cap": 1},
        {"taxa": [1, 2, 3], "triplets": [[1, 2, 4]], "cap": 1},
        {"macro": [[0, 1], 1], "cap": 2},
        {"macro": [[0, 1], [2, 3]], "cap": 5},
        {"macro": [0, 1], "cap": -1},
    ]:
        try:
            solve(case)
        except ValueError:
            continue
        raise AssertionError(case)


if __name__ == "__main__":
    check_macro_profiles()
    check_sharing()
    check_pairings()
    check_universal()
    check_search()
    check_reduction()
    print("Hybrid counts, levels, triplet containment, reduction and finite search passed.")
