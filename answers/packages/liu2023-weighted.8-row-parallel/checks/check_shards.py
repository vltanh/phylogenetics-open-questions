"""Check the shard count, load bound and ordered-index construction on sparse masks."""
from itertools import accumulate, product
import random


def verify(taxa, processors, loci):
    by_taxon = [[] for _ in range(taxa)]
    for locus, (leaves, cost) in enumerate(loci):
        for x in sorted(leaves):
            by_taxon[x].append((locus, cost))
    vertex_records = [
        (x, locus, cost) for locus, (leaves, cost) in enumerate(loci)
        for x in sorted(leaves)
    ]
    size = (len(vertex_records) + processors - 1) // processors
    blocks = [vertex_records[p * size:(p + 1) * size] for p in range(processors)]

    counts, costs = [], []
    for block in blocks:
        local_count, local_cost = [0] * taxa, [0] * taxa
        for x, locus, cost in block:
            local_count[x] += 1
            local_cost[x] += cost
        counts.append(local_count)
        costs.append(local_cost)

    prepared = [[None] * len(row) for row in by_taxon]
    for p, block in enumerate(blocks):
        offsets = [sum(count[x] for count in counts[:p]) for x in range(taxa)]
        prefixes = [sum(cost[x] for cost in costs[:p]) for x in range(taxa)]
        for x, locus, cost in block:
            assert prepared[x][offsets[x]] is None
            prepared[x][offsets[x]] = (locus, prefixes[x])
            offsets[x] += 1
            prefixes[x] += cost

    work = taxa * taxa + sum(sum(cost for _, cost in row) for row in by_taxon)
    width = (work + processors - 1) // processors
    max_cost = max((cost for _, cost in loci), default=0)
    group_count = 0
    for occurrences, intervals in zip(by_taxon, prepared):
        prefixes = list(accumulate((cost for _, cost in occurrences), initial=0))
        assert intervals == [(g, p) for (g, _), p in zip(occurrences, prefixes)]
        groups = [[] for _ in range(prefixes[-1] // width + 1)]
        for (_, cost), prefix in zip(occurrences, prefixes):
            groups[prefix // width].append(cost)
        assert [cost for group in groups for cost in group] == [c for _, c in occurrences]
        assert all(sum(group) <= width + max_cost for group in groups)
        group_count += len(groups)
    assert group_count <= taxa + processors


def main():
    cases = 0
    masks = [frozenset(i for i in range(3) if bits & (1 << i)) for bits in range(1, 8)]
    for selected in product(masks, repeat=4):
        for processors in (1, 2, 3):
            verify(3, processors, [(s, 2 + 5 * len(s)) for s in selected])
            cases += 1
    rng = random.Random(20261203)
    for _ in range(1000):
        taxa = rng.randint(1, 60)
        processors = rng.randint(1, taxa)
        loci = []
        for _ in range(rng.randint(0, 40)):
            others = rng.sample(range(1, taxa), rng.randint(0, taxa - 1))
            leaves = {0, *others}
            loci.append((leaves, rng.randint(1, 10 * taxa * taxa)))
        verify(taxa, processors, loci)
        cases += 1
    print(f"{cases} shard schedules checked")


if __name__ == "__main__":
    main()
