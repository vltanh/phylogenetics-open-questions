#!/usr/bin/env python3
"""Exact signed reversal median, using common signed strips and graph distances."""
import argparse
import json
from collections import Counter, deque
from pathlib import Path


def inverse(word):
    return tuple(-v for v in reversed(word))


def adjacency(x, y):
    return min((x, y), (-y, -x))


def condense(genomes):
    """Return block genomes and their positively oriented expansions."""
    if not genomes:
        raise ValueError("at least one input is required")
    reference = genomes[0]
    labels = {abs(x) for x in reference}
    if len(labels) != len(reference) or 0 in labels:
        raise ValueError("repeat-free nonzero markers are required")
    common = {adjacency(x, y) for x, y in zip(reference, reference[1:])}
    for genome in genomes:
        if (any(type(x) is not int for x in genome) or len(genome) != len(reference)
                or {abs(x) for x in genome} != labels):
            raise ValueError("each input must contain the same distinct integer markers")
        common.intersection_update(adjacency(x, y) for x, y in zip(genome, genome[1:]))
    starts = [0] if reference else []
    starts.extend(i for i in range(1, len(reference))
                  if adjacency(reference[i-1], reference[i]) not in common)
    blocks = tuple(tuple(reference[a:b]) for a, b in zip(starts, starts[1:] + [len(reference)]))
    rep = {s * block[0]: s * j for j, block in enumerate(blocks, 1) for s in (1, -1)}
    small = [tuple(rep[v] for v in genome if v in rep) for genome in genomes]
    return small, blocks


def inflate(small, blocks):
    return tuple(x for v in small
                 for x in (blocks[v-1] if v > 0 else inverse(blocks[-v-1])))


def distances(start):
    """Breadth-first distances in the symmetric, unweighted signed reversal graph."""
    distance = {start: 0}
    todo = deque([start])
    while todo:
        word = todo.popleft()
        for i in range(len(word)):
            for j in range(i+1, len(word)+1):
                neighbor = word[:i] + inverse(word[i:j]) + word[j:]
                if neighbor not in distance:
                    distance[neighbor] = distance[word] + 1
                    todo.append(neighbor)
    return distance


def solve(genomes, budget=None, distance_table=distances):
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("budget must be a nonnegative integer")
    small, blocks = condense(genomes)
    if budget is not None and len(blocks) > 2 * budget + 1:
        return None
    counts = Counter(small)
    sums = {}
    for i, (word, count) in enumerate(counts.items()):
        table = distance_table(word)
        if i == 0:
            candidates = small if budget is not None and len(small) > budget else table
            sums = {v: 0 for v in candidates}
        for v in sums:
            sums[v] += count * table[v]
    best = min(sums, key=sums.get)
    if budget is not None and sums[best] > budget:
        return None
    return {"score": sums[best], "median": inflate(best, blocks), "markers": len(blocks)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON array of signed marker arrays")
    parser.add_argument("--budget", type=int)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text()), args.budget)))
