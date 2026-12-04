"""Enumerate fixed refinements independently and check every output witness."""

from functools import cache
from itertools import permutations, product
from math import inf

from reconcile import Event, Segment, children_of, minimum_matching, reconcile, slice_species


def partitions(items):
    if not items:
        yield ()
        return
    for rest in partitions(items[1:]):
        yield ((items[0],), *rest)
        for index, block in enumerate(rest):
            yield (*rest[:index], (items[0], *block), *rest[index + 1:])


@cache
def group_refinements(groups):
    if len(groups) == 1:
        return (groups[0],)
    records = set()
    for blocks in partitions(groups):
        if len(blocks) >= 2:
            for children in product(*(group_refinements(block) for block in blocks)):
                records.add(tuple(sorted(children, key=repr)))
    return tuple(sorted(records, key=repr))


@cache
def refinements(gene):
    if isinstance(gene, str):
        return (gene,)
    return tuple({tree for descendants in product(*(refinements(child) for child in gene))
                  for tree in group_refinements(descendants)})


def brute_force(species, gene, costs, hard=False):
    delta, tau, loss = (costs[key] for key in ("duplication", "transfer", "loss"))

    @cache
    def score(tree):
        profiles = ()
        if not isinstance(tree, str):
            profiles = tuple(score(child) for child in tree)
        values = {}
        for layer in species.layers:
            for branch in layer:
                daughters = species.below[branch]
                exits = []
                if daughters:
                    unary = 0 if len(daughters) == 1 else (len(daughters) - 1) * loss
                    exits.extend(values[daughter] + unary for daughter in daughters)
                if isinstance(tree, str):
                    if species.leaves.get(branch) == tree:
                        exits.append(0)
                else:
                    if len(daughters) >= len(profiles):
                        exits.extend((len(daughters) - len(profiles)) * loss +
                                     sum(p[daughter] for p, daughter in zip(profiles, selection))
                                     for selection in permutations(daughters, len(profiles)))
                    if len(profiles) == 2:
                        left, right = profiles
                        exits.append(delta + left[branch] + right[branch])
                        for receiver in layer:
                            if receiver != branch:
                                exits.extend((tau + left[branch] + right[receiver],
                                              tau + left[receiver] + right[branch]))
                values[branch] = min(exits, default=inf)
            # Relax every permitted TL arc until a fixed point. A simple path has
            # at most len(layer) - 1 arcs, even when some transferred paths cost zero.
            for _ in range(len(layer) - 1):
                values.update({branch: min(values[branch], min(
                    (tau + loss + values[receiver] for receiver in layer if receiver != branch),
                    default=inf)) for branch in layer})
        return values

    def canonical(tree):
        if isinstance(tree, str):
            return tree
        return tuple(sorted(map(canonical, tree), key=repr))

    choices = (canonical(gene),) if hard else refinements(gene)
    return min(score(tree)[species.root] for tree in choices), choices


def check_witness(species, costs, root):
    assert root.segment == species.root
    delta, tau, loss = (costs[key] for key in ("duplication", "transfer", "loss"))

    def check(event):
        branch = event.segment
        daughters = species.below[branch]
        children = children_of(event)
        starts = tuple(child.segment for child in children)
        if event.kind == "present":
            assert not children and branch in species.leaves and event.cost == 0
            return species.leaves[branch]
        subtree = tuple(check(child) for child in children)
        after = sum(child.cost for child in children)
        if event.kind == "species":
            assert len(daughters) >= 2 and set(starts) <= set(daughters)
            assert 1 <= len(set(starts)) == len(starts)
            assert event.cost == after + (len(daughters) - len(starts)) * loss
        elif event.kind == "pass":
            assert len(starts) == 1 and starts == daughters and event.cost == after
        elif event.kind == "SL":
            assert len(daughters) >= 2 and len(starts) == 1 and starts[0] in daughters
            assert event.cost == after + (len(daughters) - 1) * loss
        elif event.kind == "D":
            assert starts == (branch, branch) and event.cost == after + delta
        elif event.kind == "T":
            assert len(starts) == 2 and starts[0] == branch and starts[1] != branch
            assert starts[1].slice == branch.slice and event.cost == after + tau
        else:
            assert event.kind == "TL" and len(starts) == 1 and starts[0] != branch
            assert starts[0].slice == branch.slice and event.cost == after + tau + loss
            assert children[0].kind != "TL"
        return subtree[0] if len(subtree) == 1 else tuple(sorted(subtree, key=repr))

    return check(root)


def leaf(taxon):
    return {"date": 0, "taxon": taxon}


def divergence(date, *children):
    return {"date": date, "children": children}


def check_matching():
    choices = [None, 0, 7]
    checked = 0
    for rows in (2, 3):
        columns = 3
        for entries in product(choices, repeat=rows * columns):
            prices = [entries[i * columns:(i + 1) * columns] for i in range(rows)]
            candidates = [tuple(prices[i][j] for i, j in enumerate(injection))
                          for injection in permutations(range(columns), rows)]
            expected = min((sum(candidate) for candidate in candidates if None not in candidate),
                           default=inf)
            matrix = [[None if price is None else Event("test", Segment(j, 0), price)
                       for j, price in enumerate(row)] for row in prices]
            matching = minimum_matching(matrix)
            value = inf if matching is None else sum(event.cost for event in matching)
            assert value == expected, prices
            if matching is not None:
                assert len({event.segment for event in matching}) == len(matching) == rows
            checked += 1
    return checked


def main():
    leaves = [leaf(taxon) for taxon in "ABCD"]
    species_inputs = [
        [*leaves[:2], divergence(1, 0, 1)],
        [*leaves[:3], divergence(1, 0, 2), divergence(2, 1, 3)],
        [*leaves[:3], divergence(1, 0, 1, 2)],
        [*leaves, divergence(10, 0, 1), divergence(15, 2, 3), divergence(20, 4, 5)],
        [*leaves, divergence(10, 0, 1), divergence(10, 2, 3), divergence(20, 4, 5)],
        [*leaves, divergence(2, 2, 3), divergence(9, 0, 1, 4)],
        [*leaves, divergence(1, 1, 2, 3), divergence(999, 0, 4)],
        [*leaves, divergence(1, 0, 1, 2, 3)],
    ]
    cost_triples = [(0, 0, 0), (0, 2, 1), (4, 0, 1), (3, 2, 0),
                    (12, 1, 1), (1, 8, 3), (3, 5, 1), (20, 50, 2)]
    counts = {"soft instances": 0, "scored refinements": 0, "hard instances": 0}
    for raw in species_inputs:
        species = slice_species(raw)
        taxa = tuple(sorted(species.leaves.values()))
        genes = list(taxa)
        for arity in range(2, 5):
            genes.extend(product(taxa, repeat=arity))
        for a, b, c in product(taxa, repeat=3):
            genes.append(((a, b), c))
            genes.append(((a, b, c), a, c))
        for gene, prices in product(genes, cost_triples):
            costs = dict(zip(("duplication", "transfer", "loss"), prices))
            expected, possible = brute_force(species, gene, costs)
            witness = reconcile(species, gene, costs)
            assert witness is not None and witness.cost == expected, (raw, gene, costs)
            assert check_witness(species, costs, witness) in possible, (raw, gene, costs)
            counts["soft instances"] += 1
            hard_expected, hard_choices = brute_force(species, gene, costs, hard=True)
            hard_witness = reconcile(species, gene, costs, hard_polytomies=True)
            assert (inf if hard_witness is None else hard_witness.cost) == hard_expected
            if hard_witness is not None:
                assert check_witness(species, costs, hard_witness) in hard_choices
            counts["hard instances"] += 1
            counts["scored refinements"] += len(possible)
    star = slice_species(species_inputs[-1])
    prices = {"duplication": 20, "transfer": 50, "loss": 2}
    assert reconcile(star, ("A", "B", "C", "D"), prices).cost == 0
    assert reconcile(star, ("A", "B", "C"), prices).cost == 2
    assert reconcile(star, "A", prices).cost == 6
    assert reconcile(star, ("A", "A"), prices).cost == 26
    assert reconcile(star, ("A", ("B", "C")), prices).cost > 2
    assert reconcile(star, ("A", "A", "B"), prices, hard_polytomies=True).cost == 54
    binary = slice_species(species_inputs[1])
    assert reconcile(binary, ("A", "B", "C"), prices, hard_polytomies=True) is None
    print({**counts, "matching matrices": check_matching()})


if __name__ == "__main__":
    main()
