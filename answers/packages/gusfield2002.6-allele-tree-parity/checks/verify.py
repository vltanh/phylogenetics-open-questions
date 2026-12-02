"""Compare parity phasing with exhaustive phasings on all small labelled trees."""
from functools import lru_cache
from itertools import product
import json
from random import Random

from phase import parity_constraints, phase, solve_parity, state_tree_columns


@lru_cache(maxsize=None)
def unrooted_binary(leaves):
    if leaves == 3:
        return (((0, -1), (1, -1), (2, -1)),)
    trees = []
    for tree in unrooted_binary(leaves - 1):
        for i, (a, b) in enumerate(tree):
            new_internal = -(leaves - 2)
            trees.append(tree[:i] + tree[i+1:] + ((a, new_internal), (b, new_internal),
                                                (leaves-1, new_internal)))
    return tuple(trees)


@lru_cache(maxsize=None)
def hull_table(leaves):
    """Bit masks of vertex hulls for every leaf subset on each tree."""
    tables = []
    for tree in unrooted_binary(leaves):
        adjacent = {v: [] for e in tree for v in e}
        bits = {v: 1 << k for k, v in enumerate(adjacent)}
        for a, b in tree:
            adjacent[a].append(b)
            adjacent[b].append(a)
        paths = []
        for leaf in range(leaves):
            reached = {}
            todo = [(leaf, None, bits[leaf])]
            for v, previous, mask in todo:
                reached[v] = mask
                todo.extend((u, v, mask | bits[u]) for u in adjacent[v] if u != previous)
            paths.append(tuple(reached[i] for i in range(leaves)))
        hulls = [0]
        for subset in range(1, 1 << leaves):
            base = (subset & -subset).bit_length() - 1
            mask = bits[base]
            for i in range(base + 1, leaves):
                if subset & (1 << i):
                    mask |= paths[base][i]
            hulls.append(mask)
        tables.append(tuple(hulls))
    return tuple(tables)


@lru_cache(maxsize=None)
def allowed_trees(leaves, groups):
    possible = 0
    for i, hulls in enumerate(hull_table(leaves)):
        used = 0
        for g in groups:
            if used & hulls[g]:
                break
            used |= hulls[g]
        else:
            possible |= 1 << i
    return possible


def brute(genotypes, root):
    row_choices = []
    for row in genotypes:
        permitted = [((a, b),) if a == b else ((a, b), (b, a)) for a, b in row]
        # Fix the orientation at the first heterozygous cell of each diploid row.
        for i, options in enumerate(permitted):
            if len(options) == 2:
                permitted[i] = options[:1]
                break
        row_choices.append(tuple(tuple(zip(*alleles)) if alleles else ((), ())
                                 for alleles in product(*permitted)))
    leaves = 2 * len(genotypes) + 1
    for paired in product(*row_choices):
        allele_words = tuple(hap for pair in paired for hap in pair) + (tuple(root),)
        possible = (1 << len(unrooted_binary(leaves))) - 1
        for site in zip(*allele_words):
            masks = {}
            for i, allele in enumerate(site):
                masks[allele] = masks.get(allele, 0) | (1 << i)
            possible &= allowed_trees(leaves, tuple(sorted(masks.values())))
            if not possible:
                break
        if possible:
            return True
    return False


def verify_certificate(genotypes, root, certificate):
    leaves = certificate.haplotypes
    assert len(leaves) == 2 * len(genotypes) + 1 and leaves[-1] == tuple(root)
    for g, a, b in zip(genotypes, leaves[::2], leaves[1::2]):
        assert [sorted(x) for x in zip(a, b)] == [sorted(x) for x in g]
    assert certificate.parents[0] is None and certificate.states[0] == tuple(root)
    nodes = len(certificate.clades)
    adjacent = [set() for _ in range(nodes)]
    for i, parent in enumerate(certificate.parents[1:], 1):
        assert 0 <= parent < i
        adjacent[parent].add(i)
        adjacent[i].add(parent)
    for i, clade in enumerate(certificate.clades):
        if len(clade) == 1:
            assert leaves[next(iter(clade))] == certificate.states[i]
    for states in zip(*certificate.states):
        for allele in set(states):
            vertex_set = {i for i, a in enumerate(states) if a == allele}
            seen = {next(iter(vertex_set))}
            todo = list(seen)
            for v in todo:
                for u in (adjacent[v] & vertex_set) - seen:
                    seen.add(u)
                    todo.append(u)
            assert seen == vertex_set


def replay(genotypes, root):
    actual = phase(genotypes, root)
    assert (actual is not None) == brute(genotypes, root), (genotypes, root)
    if actual:
        verify_certificate(genotypes, root, actual)
    return actual is not None


def main():
    option = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
    exhaust_yes = 0
    for cells in product(option, repeat=4):
        for root in ((0, 0), (0, 2), (2, 1)):
            exhaust_yes += replay((cells[:2], cells[2:]), root)
    rng = Random(2002602)
    seeded = 300
    seeded_yes = 0
    for _ in range(seeded):
        m = rng.randrange(1, 5)
        g = tuple(tuple(rng.choice(option) for _ in range(m)) for _ in range(3))
        root = tuple(rng.randrange(3) for _ in range(m))
        seeded_yes += replay(g, root)
    quart = 45
    quart_yes = 0
    for _ in range(quart):
        g = tuple(tuple(tuple(sorted((rng.randrange(4), rng.randrange(4)))) for _ in range(3))
                  for _ in range(3))
        quart_yes += replay(g, (0, 1, 2))
    for n in range(2, 6):
        trees = list(state_tree_columns(tuple(range(n)), 0))
        assert len({frozenset(sides) for sides in trees}) == len(trees) == n**(n-2)
    assert not replay((((0, 0), (1, 1)), ((1, 1), (0, 0)), ((1, 1), (1, 1))), (0, 0))
    assert replay(((), ()), ())
    assert phase((((0, 0),) * 1200,), (0,) * 1200) is not None
    assert solve_parity(((0b11, 0), (0b101, 1), (0b110, 0))) is None
    # The ternary site requires a non-ancestral middle state in its path.
    g = (((0, 0), (0, 1)), ((1, 1), (1, 2)))
    ancestor_star_columns = ((0, {1}), (1, {1}), (1, {2}))
    variables = {(0, 1): 0, (1, 1): 1}
    assert solve_parity(parity_constraints(g, ancestor_star_columns, variables)) is None
    assert replay(g, (0, 0))
    print(json.dumps({
        "exhaustive_two_genotypes_two_sites_three_roots": 6**4 * 3,
        "exhaustive_feasible": exhaust_yes,
        "seeded_ternary_cases": seeded,
        "seeded_ternary_feasible": seeded_yes,
        "seeded_four_allele_cases": quart,
        "seeded_four_allele_feasible": quart_yes,
        "all_binary_tree_counts": {str(leaves): len(unrooted_binary(leaves)) for leaves in (3, 5, 7)},
        "additional_checks": 9,
    }, indent=2))


if __name__ == "__main__":
    main()
