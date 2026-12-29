#!/usr/bin/env python3
"""Independent original-data replay and exhaustive hierarchy enumeration.

The oracle never uses the detector's update formula or heap implementation.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
import random
from pathlib import Path
from detect import certify


def mean(d, a, b):
    return sum((d[i][j] for i in a for j in b), Fraction()) / (len(a) * len(b))


def all_outputs(d):
    @lru_cache(None)
    def walk(p):
        if len(p) <= 1:
            return frozenset([frozenset()])
        choices = list(combinations(p, 2))
        m = min(mean(d, a, b) for a, b in choices)
        outputs = set()
        for a, b in choices:
            if mean(d, a, b) == m:
                u = tuple(sorted(a + b))
                q = tuple(sorted([x for x in p if x != a and x != b] + [u]))
                for h in walk(q):
                    outputs.add(h | {u})
        return frozenset(outputs)
    return walk(tuple((i,) for i in range(len(d))))


def replay(d, trace):
    p = {(i,) for i in range(len(d))}
    h = set()
    for event in trace:
        a, b = tuple(event["left"]), tuple(event["right"])
        assert a in p and b in p and a != b
        m = min(mean(d, x, y) for x, y in combinations(p, 2))
        assert mean(d, a, b) == m == Fraction(event["distance"])
        isolated = all(mean(d, a, c) > m and mean(d, b, c) > m for c in p - {a, b})
        assert isolated == event["isolated"]
        u = tuple(sorted(a + b))
        p = p - {a, b} | {u}
        h.add(u)
    assert len(p) == 1 and len(trace) == len(d) - 1
    return frozenset(h)


def check(d, exhaustive=True):
    result = certify([[str(x) for x in row] for row in d])
    h = replay(d, result["trace"])
    assert h == frozenset(map(tuple, result["clades"]))
    if exhaustive:
        outputs = all_outputs(d)
        assert h in outputs
        assert result["unique_binary_guide"] == (len(outputs) == 1)
    if result["unique_binary_guide"]:
        assert all(e["isolated"] for e in result["trace"])
    else:
        k = replay(d, result["alternative_trace"])
        assert h != k
        c = result["collision"]
        u = frozenset(sum(c["reference_pair"], []))
        v = frozenset(sum(c["alternative_pair"], []))
        assert u & v and u - v and v - u
        assert tuple(sorted(u)) in h and tuple(sorted(u)) not in k
    return result


def matrix(n, entries):
    d = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for (i, j), x in zip(combinations(range(n), 2), entries):
        d[i][j] = d[j][i] = Fraction(x)
    return d


@lru_cache(None)
def optimal_by_enumeration(p, q):
    from profile_witness import paths, materialize
    scored = [materialize(p, q, path) for path in paths(len(p[0][1]), len(q[0][1]))]
    maximum = max(score for score, _ in scored)
    return {rows for score, rows in scored if score == maximum}


def alignment_oracle(d, words):
    """Enumerate complete traces and every optimal intermediate alignment."""
    def walk(current, trace):
        if len(current) == 1:
            yield trace, next(iter(current.values()))
            return
        pairs = tuple(combinations(sorted(current), 2))
        least = min(mean(d, a, b) for a, b in pairs)
        for a, b in pairs:
            if mean(d, a, b) != least:
                continue
            nxt = dict(current)
            p, q = nxt.pop(a), nxt.pop(b)
            for output in optimal_by_enumeration(p, q):
                nxt[tuple(sorted(a + b))] = output
                yield from walk(nxt, trace + ((a, b),))

    return set(walk({(i,): ((i, w),) for i, w in enumerate(words)}, ()))


def check_alignment(d, words):
    from detect import alignment_test

    def key(trace):
        return frozenset(tuple(sorted(a + b)) for a, b in trace)

    oracle = alignment_oracle(d, words)
    report = alignment_test([[str(t) for t in row] for row in d], words)
    assert report["stable"] == (len({y for _, y in oracle}) == 1)
    mixed = any(key(s) != key(t) and x != y for s, x in oracle for t, y in oracle)
    assert report["distinct_guides_and_outputs"] == mixed
    for name in ("reference", "alternative", "other_guide"):
        if name in report:
            item = report[name]
            assert (tuple(item["trace"]), item["rows"]) in oracle, (words, item)
    if not report["stable"]:
        assert report["reference"]["rows"] != report["alternative"]["rows"]
    if mixed:
        p, q = (report[k] for k in report["witness_pair"])
        assert key(p["trace"]) != key(q["trace"]) and p["rows"] != q["rows"]
    return report


def check_profiles():
    count = 0
    for n in (1, 2, 3):
        for entries in product((1, 2), repeat=n*(n-1)//2):
            for words in product(("", "A", "B", "AA", "AB", "BA"), repeat=n):
                check_alignment(matrix(n, entries), words)
                count += 1
    for entries in ([4, 16, 17, 19, 18, 24], [0]*6, [1, 3, 3, 3, 3, 1]):
        for words in product(("A", "AB", "BA"), repeat=4):
            check_alignment(matrix(4, entries), words)
            count += 1
    tied = matrix(3, [0]*3)
    assert check_alignment(tied, ("AABBB", "ABABB", "ABBAB"))["stable"]
    assert check_alignment(tied, ("AABBB", "ABABB", "BABBA"))["distinct_guides_and_outputs"]
    two = check_alignment(matrix(2, [1]), ("A", "AA"))
    assert not two["stable"] and not two["distinct_guides_and_outputs"]
    return count + 3


def main():
    report = {"exhaustive_matrices": 0, "random_rational_matrices": 0,
              "large_replay_certificates": 0, "named_regressions": 0}
    for n, alphabet in [(1, [0]), (2, [0, 1, 2]), (3, [0, 1, 2]),
                        (4, [0, 1, 2]), (5, [1, 2])]:
        for entries in product(alphabet, repeat=n * (n - 1) // 2):
            check(matrix(n, entries))
            report["exhaustive_matrices"] += 1
    rng = random.Random(2015)
    for n in [5, 6, 7]:
        for _ in range(40):
            check(matrix(n, [Fraction(rng.randrange(1, 8), rng.randrange(1, 4))
                             for _ in range(n * (n - 1) // 2)]))
            report["random_rational_matrices"] += 1
    disjoint = matrix(4, [1, 3, 3, 3, 3, 1])
    assert check(disjoint)["unique_binary_guide"]
    repeated_nonmin = matrix(3, [1, 2, 2])
    assert check(repeated_nonmin)["unique_binary_guide"]
    emergent = matrix(4, [4, 16, 17, 19, 18, 24])
    assert len({emergent[i][j] for i, j in combinations(range(4), 2)}) == 6
    assert all(emergent[i][j] < emergent[i][k] + emergent[k][j]
               for i in range(4) for j in range(4) for k in range(4)
               if len({i, j, k}) == 3)
    assert not check(emergent)["unique_binary_guide"]
    assert check(matrix(6, [1] * 15))["unique_binary_guide"] is False
    report["named_regressions"] = 4
    for n in [20, 50, 100]:
        check(matrix(n, [rng.randrange(1, 50) for _ in range(n * (n - 1) // 2)]), False)
        report["large_replay_certificates"] += 1
    report["alignment_oracle_cases"] = check_profiles()
    output = Path(__file__).with_name("verification.json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
