"""Synthetic checks of the witnesses and optimum-preserving preprocessing."""

from itertools import combinations, permutations, product

from witnesses import (
    Network, lift, macro_profile, module_network, reduction, reduction_steps, tree_network, triplet,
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


def check_macro_profiles():
    tested = 0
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
            tested += 1
    return tested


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
    tests, reductions, lifted = 0, 0, 0
    for choices in product(*options):
        table = set.union(*choices)
        small, remaining, steps = reduction(table, taxa)
        assert normal_forms(table, frozenset(taxa)) == {canonical_profile(small, remaining)}
        tests += 1
        if not steps:
            continue
        reductions += 1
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
                lifted += 1
    return tests, reductions, lifted


if __name__ == "__main__":
    macros = check_macro_profiles()
    total, reduced, lifted = check_reduction()
    print(f"{macros} macro trees checked, including independent and shared witnesses.")
    print(f"{total} four-taxon dense profiles with unique normal forms, {reduced} reductions checked "
          f"at caps 0 and 1, {lifted} lifted tree witnesses.")
