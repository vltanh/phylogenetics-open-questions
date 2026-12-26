#!/usr/bin/env python3
"""Independent exact-arithmetic checks; does not invoke Lean."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import random

from profile import Profile, local_probability


def all_words(alphabet, limit):
    for n in range(limit + 1):
        yield from product(alphabet, repeat=n)


def residual(records, prefix):
    raw = {}
    for path, weight in records:
        if path[:len(prefix)] == prefix:
            tail = path[len(prefix):]
            raw[tail] = raw.get(tail, F(0)) + weight
    total = sum(raw.values(), F(0))
    return tuple(sorted((tail, weight / total) for tail, weight in raw.items() if weight))


def direct_channel(path, query, emission, deletion):
    """Enumerate deletion masks, then use literal product emission probabilities."""
    result = F(0)
    for keep in product([False, True], repeat=len(path)):
        retained = [v for v, flag in zip(path, keep) if flag]
        if len(retained) == len(query):
            weight = deletion ** (len(path) - len(query)) * (1 - deletion) ** len(query)
            for v, symbol in zip(retained, query):
                weight *= emission[v].get(symbol, 0)
            result += weight
    return result


def event_probability(law, suffix, exact):
    return sum((weight for word, weight in law
                if word == suffix or (not exact and word[:len(suffix)] == suffix)), F(0))


def check_profile(records, candidate_paths, query_checks=False):
    profile = Profile(records)
    weights = {}
    for path, weight in records:
        weights[path] = weights.get(path, F(0)) + weight
    total = sum(weights.values(), F(0))
    law = {path: weight / total for path, weight in weights.items()}
    graph = profile.local_graph()
    local_equal = True
    for path in candidate_paths:
        expected = law.get(path, F(0))
        assert profile.probability(path) == expected, (path, expected)
        local_equal &= local_probability(graph, path) == expected
    diag = profile.diagnostic()
    assert diag["faithful_without_splitting"] == local_equal
    # Independent minimality calculation uses entire conditional suffix distributions.
    prefixes = {()}
    for path, weight in records:
        if weight:
            prefixes.update(path[:k] for k in range(1, len(path) + 1))
    keys = {(prefix[-1] if prefix else "", residual(records, prefix)) for prefix in prefixes}
    assert len(profile.states) == len(keys)
    for witness in diag["witnesses"]:
        a, b = tuple(witness["prefix_a"]), tuple(witness["prefix_b"])
        suffix = tuple(witness["suffix"])
        exact = witness["event"] == "exact suffix"
        pa = event_probability(residual(records, a), suffix, exact)
        pb = event_probability(residual(records, b), suffix, exact)
        assert pa != pb
        assert pa == F(witness["conditional_a"])
        assert pb == F(witness["conditional_b"])
    queries = 0
    if query_checks:
        emission = {v: {"A": F(1, 3), "C": F(2, 3)}
                    for path, _ in records for v in path}
        max_len = max(map(len, weights))
        for deletion in [F(0), F(1, 3), F(1)]:
            probability_sum = F(0)
            for query in all_words("AC", max_len):
                expected = sum((weight / total * direct_channel(path, query, emission, deletion)
                                for path, weight in records), F(0))
                obtained = profile.query_probability(query, emission, deletion)
                assert obtained == expected
                probability_sum += obtained
                queries += 1
            assert probability_sum == 1
    return len(candidate_paths), len(diag["witnesses"]), queries


def diamonds(bits):
    path = ["d0"]
    for i, bit in enumerate(bits):
        path.extend([f"c{i}_{bit}", f"d{i+1}"])
    return tuple(path)


def main():
    counts = {"ensembles": 0, "path_comparisons": 0, "witnesses": 0,
              "channel_comparisons": 0, "diamond_families": 0,
              "matrix_cases": 0, "false_hit_cases": 0}
    paths = [tuple(chr(97 + i) for i in range(3) if mask & (1 << i)) for mask in range(8)]
    for index, weights in enumerate(product(range(3), repeat=len(paths))):
        if not any(weights):
            continue
        records = [(path, F(weight)) for path, weight in zip(paths, weights) if weight]
        comparisons, witnesses, queries = check_profile(records, paths, index % 101 == 0)
        counts["ensembles"] += 1
        counts["path_comparisons"] += comparisons
        counts["witnesses"] += witnesses
        counts["channel_comparisons"] += queries
    rng = random.Random(200402)
    for _ in range(150):
        records = []
        for _ in range(25):
            path = tuple(f"v{i}" for i in range(7) if rng.randrange(2))
            records.append((path, F(rng.randrange(1, 8), rng.randrange(1, 8))))
        all_paths = [tuple(f"v{i}" for i in range(7) if mask & (1 << i)) for mask in range(128)]
        comparisons, witnesses, queries = check_profile(records, all_paths)
        counts["ensembles"] += 1
        counts["path_comparisons"] += comparisons
        counts["witnesses"] += witnesses
    for n in range(1, 13):
        bits = (0,) * n
        records = [(diamonds(bits), F(1)), (diamonds((1,) * n), F(1))]
        profile = Profile(records)
        graph = profile.local_graph()
        retained = sum((local_probability(graph, path) for path, _ in records), F(0))
        assert retained == F(2, 2**n)
        if n >= 2:
            other = (0,) + (1,) * (n - 1)
            alternate = Profile([(diamonds(other), F(1)),
                                 (diamonds(tuple(1 - b for b in other)), F(1))])
            assert alternate.local_graph() == graph
            assert set(alternate.weights).isdisjoint(profile.weights)
        for query in product([0, 1], repeat=n):
            assert local_probability(graph, diamonds(query)) == F(1, 2**n)
            assert profile.probability(diamonds(query)) == (F(1, 2) if len(set(query)) == 1 else 0)
        counts["diamond_families"] += 1
    # Exhaustive matrix fusion checks, independent of profile implementation.
    for entries in product(range(3), repeat=6):
        if not any(entries):
            continue
        w = [list(map(F, entries[:3])), list(map(F, entries[3:]))]
        r = list(map(sum, w))
        c = [sum(row[j] for row in w) for j in range(3)]
        total = sum(r)
        exact = all(w[i][j] == r[i] * c[j] / total for i in range(2) for j in range(3))
        minors = all(w[0][j] * w[1][k] == w[0][k] * w[1][j]
                     for j in range(3) for k in range(3))
        assert exact == minors
        counts["matrix_cases"] += 1
    # Calibration includes strongly nonuniform nulls and arbitrary mixtures.
    for a, b, c, k in product(range(1, 6), repeat=4):
        null = [F(a, a+b+c), F(b, a+b+c), F(c, a+b+c)]
        alternative = [F(k, k+2), F(1, k+2), F(1, k+2)]
        evidence = [p/q for p,q in zip(alternative, null)]
        assert sum(q*e for q,e in zip(null,evidence)) == 1
        for threshold in [F(1), F(3,2), F(2), F(4), F(10)]:
            hits = sum(q for q,e in zip(null,evidence) if e >= threshold)
            assert hits <= 1/threshold
            counts["false_hit_cases"] += 1
    # Long inputs exercise iterative construction, witness extraction and forward evaluation.
    tail = tuple(f"long{i}" for i in range(5000))
    long_profile = Profile([(("a",) + tail + ("x",), 1),
                            (("b",) + tail + ("y",), 1)])
    assert len(long_profile.states) == 10005
    first, second = long_profile.by_vertex["long0"]
    suffix, exact, pa, pb = long_profile._distinguish(first.state, second.state)
    assert suffix[-1] in {"x", "y"} and pa != pb
    assert long_profile.probability(("a",) + tail + ("x",)) == F(1,2)
    rejected = 0
    for records in [[], [(("a",), -1)], [(("a", "b"), 1), (("b", "a"), 1)]]:
        try:
            Profile(records)
        except ValueError:
            rejected += 1
    assert rejected == 3
    counts["long_path_length"] = 5002
    counts["invalid_inputs_rejected"] = rejected
    text = json.dumps(counts, indent=2, sort_keys=True)
    Path(__file__).with_name("results.json").write_text(text + "\n")
    print(text)


if __name__ == "__main__":
    main()
