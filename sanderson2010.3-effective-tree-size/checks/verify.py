"""Check the reduction against all four-way partitions on small labelled inputs."""

from itertools import combinations, product
from random import Random


def partitions(taxa, blocks=()):
    if not taxa:
        if len(blocks) == 4:
            yield blocks
        return
    x, *rest = taxa
    for i, block in enumerate(blocks):
        yield from partitions(rest, (*blocks[:i], (*block, x), *blocks[i + 1:]))
    if len(blocks) < 4:
        yield from partitions(rest, (*blocks, (x,)))


def subsets(xs):
    for n in range(len(xs) + 1):
        yield from combinations(xs, n)


def instance_order(n):
    totals = tuple(range(n + 3))
    quartets = {frozenset(q): 1 << i for i, q in enumerate(combinations(totals, 4))}
    masks = {}
    for S in subsets(totals):
        masks[S] = tuple(sum(quartets[frozenset(r)] for r in product(*blocks))
                         for blocks in partitions(S))
    return totals, quartets, masks


def verify(n, graph, index):
    taxa, quartets, masks = index
    a, b, c = n, n + 1, n + 2
    loci = {}
    for Q, bit in quartets.items():
        originals = tuple(sorted(x for x in Q if x < n))
        if all(edge in graph for edge in combinations(originals, 2)) or (
                len(originals) == 2 and a in Q and b in Q):
            loci[Q] = bit
    observations = sum(loci.values())
    assert all(any(x in L and y in L for L in loci) for x, y in combinations(taxa, 2))
    decoded = {e for e in combinations(range(n), 2) if frozenset((*e, b, c)) in loci}
    assert decoded == graph

    optimum = 0
    for S, witness_masks in masks.items():
        decisive = all(observations & mask for mask in witness_masks)
        if decisive:
            optimum = max(optimum, len(S))
        if len(S) >= 5:
            clique = all(e in graph for e in combinations((x for x in S if x < n), 2))
            assert decisive == clique
        elif len(S) == 4:
            assert decisive == (frozenset(S) in loci)
    cliques = [S for S in subsets(tuple(range(n)))
               if all(e in graph for e in combinations(S, 2))]
    size = max(map(len, cliques))
    assert optimum == size + 3
    if size >= 2:
        expect = {tuple((*C, a, b, c)) for C in cliques if len(C) == size}
        actual = {S for S, rows in masks.items() if len(S) == optimum
                  and all(observations & mask for mask in rows)}
        assert actual == expect


def main():
    count = 0
    for n in range(1, 6):
        index = instance_order(n)
        for graph in subsets(tuple(combinations(range(n), 2))):
            verify(n, set(graph), index)
            count += 1
    rng = Random(2010)
    n = 6
    index = instance_order(n)
    for _ in range(64):
        graph = {e for e in combinations(range(n), 2) if rng.random() < 0.5}
        verify(n, graph, index)
        count += 1
    print(f"{count:,} graph reductions passed checks over all taxon subsets and four-way partitions.")


if __name__ == "__main__":
    main()
