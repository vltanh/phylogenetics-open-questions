"""Enumerate shared clusters and check compact solutions against unrestricted optima."""

import json
import random
import subprocess
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from check_minimum import literal_tree
from independent_sequences import compatible, trees

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from compact import RangeMinimum, solve


def legal_choices(allowed, state):
    for size in range(2, len(state) + 1):
        for choice in combinations(state, size):
            if sum(choice) in allowed:
                yield choice


@lru_cache(None)
def optimum(allowed, state):
    """Unrestricted recurrence and common nonbinary events of all maximizers."""
    if len(state) == 1:
        return 0, ()
    best = -1
    for choice in legal_choices(allowed, state):
        rest = tuple(sorted((set(state) - set(choice)) | {sum(choice)}))
        n, forced = optimum(allowed, rest)
        if len(choice) > 2:
            forced = tuple(sorted((*forced, tuple(sorted(choice)))))
        if n + 1 > best:
            best, events = n + 1, forced
        elif n + 1 == best:
            assert forced == events
    assert best > 0
    return best, events


def check(taxa, answer, weights, allowed):
    m = len(taxa)
    leaves = [1 << int(x) for x in taxa]
    state = tuple(sorted(leaves))
    n, forced = optimum(allowed, state)
    assert n == answer["length_including_final_residual_pair"]
    assert Counter(map(len, forced)) == Counter(answer["forced_arities"])
    represented = set(leaves)
    support = list(leaves)
    for node in answer["decomposition"]:
        parts = [support[i] for i in node["children"]]
        assert len(parts) >= 2
        support.append(sum(parts))
        if node["mode"] == "free":
            represented.update(
                sum(c) for r in range(2, len(parts) + 1) for c in combinations(parts, r)
            )
        else:
            assert node["mode"] == "forced" and tuple(sorted(parts)) in forced
            represented.add(sum(parts))
    assert represented == allowed

    def key(bits):
        return sum(
            weights[str(i)] for i in range(m) if (bits >> i) & 1
        ), bits.bit_count()

    sol = answer["minimum"]
    if m == 1:
        assert sol is None
    else:
        mask = sum(1 << int(x) for x in sol["cluster"])
        assert mask in allowed
        assert (
            key(mask)
            == (sol["weight"], sol["size"])
            == min(key(sum(a)) for a in legal_choices(allowed, state))
        )
    live = dict(enumerate(leaves))
    profile = []
    for i, ids in enumerate(answer["steps"]):
        assert len(ids) >= 2 and len(ids) == len(set(ids))
        expected = len(next(legal_choices(allowed, tuple(live.values()))))
        choice = tuple(sorted(live.pop(c) for c in ids))
        assert len(ids) == expected and sum(choice) in allowed
        if len(ids) > 2:
            profile.append(choice)
        live[m + i] = sum(choice)
    assert tuple(sorted(profile)) == forced
    assert list(live.values()) == [(1 << m) - 1]


def families():
    rng = random.Random(201407)
    for n in range(1, 8):
        all_trees = trees((1 << n) - 1)
        records = {}
        for m in (1, 2, 3, 5):
            if n <= 3 or n == 4 and m <= 3 or n == 5 and m <= 2:
                batches = combinations_with_replacement(range(len(all_trees)), m)
            else:
                batches = (
                    [rng.randrange(len(all_trees)) for _ in range(m)]
                    for _ in range(250)
                )
            for indices in batches:
                for i in indices:
                    if i not in records:
                        records[i] = literal_tree(all_trees[i], n)
                hard = frozenset().union(*(all_trees[i] for i in indices))
                allowed = frozenset(
                    a for a in range(1, 1 << n) if all(compatible(a, b) for b in hard)
                )
                weights = {str(x): rng.randrange(4) for x in range(n)}
                answer = solve(
                    {"trees": [records[i] for i in indices], "weights": weights}
                )
                check(answer["taxa"], answer, weights, allowed)
        optimum.cache_clear()


def walk_minima():
    rng = random.Random(1983)
    for n in [*range(1, 66), 199, 1025, 16383, 16384, 16385]:
        walk = [0]
        for _ in range(n - 1):
            walk.append(walk[-1] + rng.choice((-1, 1)))
        index = RangeMinimum(walk)
        for _ in range(150):
            i, j = sorted((rng.randrange(n), rng.randrange(n)))
            pos = index.query(i, j)
            assert i <= pos <= j and walk[pos] == min(walk[i : j + 1])


def boundaries():
    for trees_in in ([], [["a", "a"]], [["a"]], [""], ["a", "b"], [["a", 3]]):
        try:
            solve({"trees": trees_in})
        except ValueError:
            continue
        raise AssertionError(trees_in)
    for weights in (None, {"a": -1}, {"a": False}, {"a": 1.5}, {}, {"b": 0}):
        try:
            solve({"trees": ["a"], "weights": weights})
        except ValueError:
            continue
        raise AssertionError(weights)
    labels = [str(i) for i in range(4096)]
    comb = labels[0]
    for x in labels[1:]:
        comb = [comb, x]
    answer = solve({"trees": [comb, labels, comb]})
    assert len(answer["steps"]) == len(labels) - 1 and not answer["forced_arities"]
    for example in ("example.json", "weighted_example.json"):
        data = json.loads((ROOT / "checks" / example).read_text())
        answer = solve(data)
        assert answer["forced_arities"] == [4]
        assert [len(c) for c in answer["steps"]] == [2, 4, 2]
        assert set(answer["minimum"]["cluster"]) == set(
            "abcd" if "weights" in data else "ef"
        )


def regressions():
    for name in ("check_minimum", "independent_sequences"):
        path = ROOT / "checks" / name
        result = subprocess.check_output(
            [sys.executable, "-B", str(path.with_suffix(".py"))]
        )
        assert json.loads(result) == json.loads(path.with_suffix(".json").read_text())
    print("Literal sibling unions, weights and contractions passed.")


if __name__ == "__main__":
    walk_minima()
    boundaries()
    families()
    print("Compact families, weighted minima and longest schedules passed.")
    regressions()
