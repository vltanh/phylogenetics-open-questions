"""Independent complete enumeration of nonbinary rooted trees on six labels."""

import itertools
import json
from functools import lru_cache
from pathlib import Path


def partitions(items):
    if not items:
        yield ()
        return
    x, *rest = items
    for part in partitions(rest):
        yield ((x,),) + part
        for k in range(len(part)):
            yield part[:k] + ((x,) + part[k],) + part[k + 1 :]


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    ans = []
    for part in partitions(labels):
        if len(part) < 2:
            continue
        ans.extend(itertools.product(*(trees(block) for block in part)))
    return tuple(ans)


def clusters(tree):
    if isinstance(tree, int):
        return frozenset({tree}), set()
    children = [clusters(c) for c in tree]
    leaves = frozenset().union(*(x[0] for x in children))
    family = {leaves}
    family.update(*(x[1] for x in children))
    return leaves, family


def triplets(tree):
    labels, family = clusters(tree)
    return {
        (a, b, c)
        for a, b in itertools.combinations(sorted(labels), 2)
        for c in labels - {a, b}
        if any(a in C and b in C and c not in C for C in family)
    }


def main():
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    profile = data["inputs"]
    profiles = [triplets(t) for t in profile]
    candidate = data["witness"]
    universe = trees(tuple(range(6)))
    scores = [(sum(len(triplets(t) & r) for r in profiles), t) for t in universe]
    maximum = max(x[0] for x in scores)
    optima = [t for score, t in scores if score == maximum]
    distinct = {
        tuple(sorted(tuple(sorted(C)) for C in clusters(t)[1])) for t in universe
    }
    assert len(distinct) == len(universe) == 2752
    assert maximum == 40
    assert len(optima) == 1
    assert clusters(optima[0]) == clusters(candidate)
    assert all((0, 2, 1) not in r for r in profiles)
    assert (0, 2, 1) in triplets(candidate)
    forced = {frozenset(C) for C in ({0, 5}, {0, 4, 5}, {0, 3, 4, 5}, {0, 2, 3, 4, 5})}
    for C in forced:
        assert max(score for score, t in scores if C not in clusters(t)[1]) <= 39
    print(
        json.dumps(
            {
                "nonbinary_inclusive_candidates": len(universe),
                "unique_optimum": maximum,
                "second_score": max(score for score, t in scores if score < maximum),
                "unsupported_triplet": "02|1",
                "forced_clusters": sorted([sorted(C) for C in forced], key=len),
                "source": "independent recursive set-partition enumeration with cluster-based triplet scoring",
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
