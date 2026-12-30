"""Check CASS by wiring each candidate and enumerating parent choices directly."""

import json
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement

import verify as v


def mixed(clusters, budget):
    stats = Counter()

    @cache
    def solve(required, active, k, forced):
        stats[k, "states"] += 1
        if k == 0:
            assert not forced
            tree = v.build_tree(required, active, True)
            return () if tree is None else (tree,)
        result = []
        for x in (0,) if forced else (0, *active):
            kept = tuple(a for a in active if a != x)
            if not kept:
                continue
            before = v.restrict(required, sum(kept))
            branches = set()
            for proper in (True, False):
                after, groups = v.collapse(before, kept, proper)
                assert v.laminar(before) == v.laminar(after)
                if k == 1 or not x:
                    branches.add((before, kept, False))
                if k > 1 and (x or forced):
                    branches.add((after, groups, False))
                    if x and kept != groups:
                        branches.add((before, kept, True))
            for after, groups, dummy in sorted(
                branches, key=lambda row: (row[1], row[2])
            ):
                for net in solve(after, groups, k - 1, dummy):
                    base = v.expand(net, before, kept, groups)
                    assert v.represents(base, before)
                    for i, j in combinations_with_replacement(range(len(base.arcs)), 2):
                        stats[k, "pairs"] += 1
                        test = v.hang(base, i, j, x)
                        if v.represents(test, required):
                            result.append(test)
                            stats[k, "accepted"] += 1
        return tuple(result)

    return solve(clusters, v.TAXA, budget, False), stats


def main():
    data = json.loads((v.HERE / "witness.json").read_text())
    clusters = frozenset(v.mask(c) for c in data["clusters"])
    for budget in range(4):
        outputs, stats = mixed(clusters, budget)
        assert outputs == ()
        if budget == 3:
            paper = (v.HERE.parent / "docs/paper.tex").read_text()
            for k in range(1, 4):
                row = f"{k}&{stats[k, 'pairs']}&{stats[k, 'accepted']}"
                assert row + r"\\" in paper or row + "\n" in paper
        print("Unpruned graph search", budget, sorted(stats.items()))


if __name__ == "__main__":
    main()
