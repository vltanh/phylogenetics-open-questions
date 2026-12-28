"""Enumerate rooted simple generators and their leaf placements at the induction boundary."""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decks import check_deletions
from outgroup import Rooted


def connected_after_deletion(arcs, omit):
    live = {0}
    changed = True
    while changed:
        before = len(live)
        for i, (a, b) in enumerate(arcs):
            if i != omit and (a in live or b in live):
                live.update((a, b))
        changed = len(live) != before
    return all(a in live and b in live for a, b in arcs)


def canonical(kinds, arcs):
    classes = [[i for i, value in enumerate(kinds) if value == k] for k in "rths"]
    renamings = product(*(permutations(part) for part in classes))
    def encode(parts):
        mapping = {v: i for i, v in enumerate(sum(parts, ()))}
        return tuple(sorted((mapping[a], mapping[b]) for a, b in arcs))

    return min(encode(parts) for parts in renamings)


def generate(rank, sinks):
    """Grow a topological order, keeping the available outgoing stubs."""
    needed = {"t": rank + sinks - 2, "h": rank - sinks, "s": sinks}
    found = set()

    def extend(kinds, arcs, free):
        if not free:
            if not any(needed.values()) and all(
                    connected_after_deletion(arcs, j) for j in range(len(arcs))):
                found.add(canonical(kinds, arcs))
            return
        w = len(kinds)
        for kind, (indegree, outdegree) in (("t", (1, 2)), ("h", (2, 1)), ("s", (2, 0))):
            if needed[kind] <= 0:
                continue
            needed[kind] -= 1
            for tails in sorted(set(combinations(free, indegree))):
                pool = list(free)
                for tail in tails:
                    pool.remove(tail)
                extend(kinds + kind, arcs + [(u, w) for u in tails],
                       pool + [w] * outdegree)
            needed[kind] += 1

    extend("r", [], [0, 0])
    return sorted(found)


def lengths(labels, slots):
    if slots == 1:
        yield (labels,)
    else:
        for m in range(labels + 1):
            for rest in lengths(labels - m, slots - 1):
                yield (m,) + rest


def realize(generator, load, sinks):
    """Resolve parallel sides, append sink leaves and subdivide edge sides."""
    n = max(max(a, b) for a, b in generator) + 1
    labels = {}
    arcs = set()
    for j in range(n - sinks, n):
        labels[f"t{j}"] = n
        arcs.add((j, n))
        n += 1
    for j, ((a, b), side) in enumerate(zip(generator, load, strict=True)):
        for t in range(side):
            arcs.update(((a, n), (n, n + 1)))
            labels[f"e{j}_{t}"] = n + 1
            a = n
            n += 2
        if (a, b) in arcs:
            return None
        arcs.add((a, b))
    return Rooted(0, labels, frozenset(arcs))


def main():
    for rank in (1, 2, 3):
        stats = Counter()
        leaves = max(4, rank + 2)
        for sinks in range(1, rank + 1):
            for generator in generate(rank, sinks):
                stats["generators"] += 1
                for load in lengths(leaves - sinks, len(generator)):
                    dag = realize(generator, load, sinks)
                    if dag is not None:
                        stats["placements"] += 1
                        stats["hidden_cards"] += check_deletions(dag)
        print(json.dumps({"rank": rank, "leaves": leaves, **stats}), flush=True)


if __name__ == "__main__":
    main()
