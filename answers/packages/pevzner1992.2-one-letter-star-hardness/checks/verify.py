"""Test edit costs and compare the binary reduction with direct clique enumeration."""

import importlib.util
import json
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

from check_reduction import star_audit

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("star_reduction", ROOT / "reduction.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def edit(a, b):
    """Levenshtein distance with the unit metric."""
    dp = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        cur = [i]
        for j, y in enumerate(b, 1):
            cur.append(min(cur[-1] + 1, dp[j] + 1, dp[j - 1] + int(x != y)))
        dp = cur
    return dp[-1]


def spacing():
    tests = 0
    for n, d in product(range(1, 14), range(1, 5)):
        words = [
            "".join("1" if i in S else "0" for i in range(n))
            for k in range(d + 1)
            for S in combinations(range(0, n, d), k)
        ]
        for a, b in combinations(words, 2):
            assert edit(a, b) == sum(x != y for x, y in zip(a, b))
            tests += 1
    assert edit("1010", "0101") == 2
    return tests


def solve_graph(bits, r):
    """Enumerate the r-cliques from pair distances and solve exact cover on their masks."""
    n = len(bits)

    def link(i, j):
        return (bits[i] ^ bits[j]).bit_count() == 2

    candidates = [[] for _ in bits]
    for i in range(n):
        neighbors = [j for j in range(i + 1, n) if link(i, j)]
        for subset in combinations(neighbors, r - 1):
            if all(link(x, y) for x, y in combinations(subset, 2)):
                row = (i,) + subset
                mask = sum(1 << j for j in row)
                for j in row:
                    candidates[j].append(mask)

    @cache
    def cover(active):
        if not active:
            return ()
        current = active
        best = None
        while current:
            bit = current & -current
            current -= bit
            i = bit.bit_length() - 1
            choices = [mask for mask in candidates[i] if active & mask == mask]
            if not choices:
                return None
            if best is None or len(choices) < len(best):
                best = choices
        for mask in best:
            result = cover(active ^ mask)
            if result is not None:
                return (mask,) + result
        return None

    return cover((1 << n) - 1)


def score(bits, groups):
    lam = len(bits) - len(groups[0])

    def dist(i, j):
        return (bits[i] ^ bits[j]).bit_count()

    return 2 * lam * sum(dist(0, i) for i in range(1, len(bits))) + 2 * sum(
        dist(i, j) for group in groups for i, j in combinations(group, 2)
    )


def check(data, zero, exists, swap=False):
    inst = mod.instance(data, zero)
    words = inst["words"]
    bits = [int(w, 2) for w in words]
    assert len(bits) == len(set(bits))
    n, r = len(words) - 1, inst["ell"] - 1
    assert r == data["r"] and n % r == 0
    width = len(words[0])
    assert width <= 3 * n and all(len(w) == width and "1" not in w[1::2] for w in words)
    assert all(v.bit_count() == 2 for v in bits[1:]) and bits[0].bit_count() == (
        0 if zero else 2
    )
    assert max(sum(int(x) for x in col) for col in zip(*words)) <= r + 2 - int(zero)
    lower = 2 * (n - r + 1) * sum(
        (bits[0] ^ v).bit_count() for v in bits[1:]
    ) + 2 * n * (r - 1)
    assert lower == inst["doubled_threshold"]
    sol = solve_graph(bits[1:], r)
    assert (sol is not None) == exists
    if sol is not None:
        groups = [[i + 1 for i in range(n) if mask >> i & 1] for mask in sol]
        assert score(bits, groups) == lower
    if swap:
        sample = [list(range(i, i + r)) for i in range(1, n + 1, r)]
        packed = score(bits, sample)
        assert packed > lower
        for i in range(1, n + 1):
            bits[0], bits[i] = bits[i], bits[0]
            assert score(bits, sample) > packed
            bits[0], bits[i] = bits[i], bits[0]
    return n


def families():
    triples = list(combinations(range(6), 3))
    for F in combinations(triples, 6):
        if Counter(i for t in F for i in t) == Counter({i: 3 for i in range(6)}):
            yield (
                [list(t) for t in F],
                any(set(a).isdisjoint(b) for a, b in combinations(F, 2)),
            )


def verify():
    summary = star_audit()
    summary["edit_pairs"] = spacing()
    results = Counter()
    for F, exists in families():
        check({"r": 3, "triples": F}, False, exists)
        results[str(exists)] += 1
    summary["regular_systems"] = dict(results)
    summary["width_cases"] = []
    for path, exists in [("positive", True), ("negative", False)]:
        data = json.loads((ROOT / "examples" / (path + ".json")).read_text())
        for r in (3, 4, 5):
            for zero in [False, True]:
                n = check(dict(data, r=r), zero, exists, True)
                summary["width_cases"].append(
                    {"r": r, "zero": zero, "exists": exists, "leaves": n}
                )
    for data in [
        {},
        {"r": 3, "triples": [[0, 1, 2]]},
        {"r": 4, "triples": [[0, 0, 1]]},
    ]:
        try:
            mod.instance(data)
        except ValueError:
            continue
        raise AssertionError(data)
    return summary


if __name__ == "__main__":
    report = verify()
    assert report == json.loads((ROOT / "checks/verification.json").read_text())
    print("All reduction and edit-cost checks passed.")
