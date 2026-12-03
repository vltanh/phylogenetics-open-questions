"""Exhaustive four-taxon and seeded five-taxon transcript checks."""

from functools import cache
from itertools import combinations
from random import Random


@cache
def hierarchies(leaves):
    """Enumerate unordered rooted binary trees by their clades."""
    whole = frozenset(leaves)
    if len(leaves) == 1:
        return (frozenset((whole,)),)
    result = []
    for size in range(len(leaves) - 1):
        for rest in combinations(leaves[1:], size):
            left = (leaves[0], *rest)
            right = tuple(x for x in leaves if x not in left)
            for ltree in hierarchies(left):
                for rtree in hierarchies(right):
                    result.append(ltree | rtree | {whole})
    return tuple(result)


def reply(tree, query):
    pairs = [pair for pair in combinations(query, 2)
             if any(frozenset(pair) == clade.intersection(query) for clade in tree)]
    assert len(pairs) == 1
    return pairs[0]


def children(hierarchy, clade):
    proper = [below for below in hierarchy if below < clade]
    return tuple(sorted((c for c in proper if not any(c < d for d in proper)),
                        key=lambda c: min(c)))


def components(leaves, transcript):
    blocks = [frozenset((leaf,)) for leaf in leaves]
    for query, (a, b) in transcript:
        if not set(query) <= leaves:
            continue
        first = next(block for block in blocks if a in block)
        second = next(block for block in blocks if b in block)
        if first != second:
            blocks.remove(first)
            blocks.remove(second)
            blocks.append(first | second)
    return frozenset(blocks)


def partition_set(blocks):
    blocks = tuple(blocks)
    whole = frozenset.union(*blocks)
    return {frozenset((side, whole - side))
            for size in range(len(blocks) - 1)
            for chosen in combinations(blocks[1:], size)
            for side in (frozenset.union(blocks[0], *chosen),)}


def optimal_depth(leaves, targets, output):
    queries = tuple(combinations(leaves, 3))
    table = tuple(tuple(reply(tree, q) for q in queries) for tree in targets)
    labels = tuple(map(output, targets))

    @cache
    def depth(states):
        if len({labels[index] for index in states}) == 1:
            return 0
        bounds = []
        for query_index in range(len(queries)):
            branches = {}
            for index in states:
                answer = table[index][query_index]
                branches.setdefault(answer, []).append(index)
            if len(branches) > 1:
                bounds.append(1 + max(depth(tuple(branch)) for branch in branches.values()))
        return min(bounds)

    return depth(tuple(range(len(targets))))


def root_first_cost(whole, observed, oracle):
    transcript = list(observed)

    def process(leaves):
        if len(leaves) <= 2:
            return 0
        count = 0
        blocks = components(leaves, transcript)
        while len(blocks) > 2:
            query = tuple(sorted(min(block) for block in sorted(blocks, key=min)[:3]))
            transcript.append((query, reply(oracle, query)))
            blocks = components(leaves, transcript)
            count += 1
        assert blocks == frozenset(children(oracle, leaves))
        return count + sum(process(block) for block in blocks)

    return process(whole)


def verify(leaves, supplied):
    whole = frozenset(leaves)
    population = hierarchies(leaves)
    targets = tuple(tree for tree in population
                    if all(reply(tree, q) == answer for q, answer in supplied))
    assert targets
    strict = frozenset.intersection(*targets)
    root_output = lambda tree: frozenset(children(tree, whole))
    initial = components(whole, supplied)
    assert {root_output(tree) for tree in targets} == partition_set(initial)
    assert optimal_depth(leaves, targets, root_output) == len(initial) - 2
    work = 0
    projected_sizes = 1
    for clade in strict:
        child_sets = children(strict, clade)
        if not child_sets:
            continue
        names = tuple(range(len(child_sets)))
        child_label = {leaf: i for i, child in enumerate(child_sets) for leaf in child}
        local = []
        for query, pair in supplied:
            if not set(query) <= clade:
                continue
            projected = tuple(sorted(child_label[x] for x in query))
            if len(set(projected)) == 3:
                local.append((projected, tuple(sorted(child_label[x] for x in pair))))
        resolutions = tuple(tree for tree in hierarchies(names)
                            if all(reply(tree, q) == answer for q, answer in local))
        projected_sizes *= len(resolutions)
        work += optimal_depth(names, resolutions, lambda tree: tree)
    assert projected_sizes == len(targets)
    assert optimal_depth(leaves, targets, lambda tree: tree) == work
    for tree in targets:
        bound = sum(len(components(clade, supplied)) - 2
                    for clade in tree if len(clade) >= 2)
        assert root_first_cost(whole, supplied, tree) <= bound


def all_small_transcripts(leaves):
    queries = tuple(combinations(leaves, 3))
    for tree in hierarchies(leaves):
        full = tuple((query, reply(tree, query)) for query in queries)
        for size in range(len(queries) + 1):
            yield from combinations(full, size)


if __name__ == '__main__':
    four = (0, 1, 2, 3)
    five = (0, 1, 2, 3, 4)
    exhaustive = set(all_small_transcripts(four))
    for evidence in exhaustive:
        verify(four, evidence)
    rng = Random(1996)
    queries = tuple(combinations(five, 3))
    random_evidence = {()}
    for _ in range(160):
        target = rng.choice(hierarchies(five))
        sampled = sorted(rng.sample(queries, rng.randrange(1, len(queries) + 1)))
        random_evidence.add(tuple((q, reply(target, q)) for q in sampled))
    for evidence in random_evidence:
        verify(five, evidence)
    print(f'Passed {len(exhaustive)} four-taxon transcripts and '
          f'{len(random_evidence)} five-taxon transcripts.')
