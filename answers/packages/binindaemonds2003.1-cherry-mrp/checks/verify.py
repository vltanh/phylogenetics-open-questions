#!/usr/bin/env python3
"""Independent exhaustive phylogenetic verification.

Trees are enumerated by recursive set partitions, and every character is scored
by minimum ancestral-state assignment. The checker does not use the 1/2 score
formula to compute a tree's score.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path
import random
import re

from solve import MatchingOracle, parse_profile, solve_data


@lru_cache(None)
def partitions(xs):
    if not xs:
        return ((),)
    x, tail = xs[0], xs[1:]
    ans = []
    for p in partitions(tail):
        ans.append(((x,),) + p)
        for i in range(len(p)):
            ans.append(p[:i] + ((x,) + p[i],) + p[i+1:])
    return tuple(ans)


@lru_cache(None)
def all_trees(xs):
    if len(xs) == 1:
        return (xs[0],)
    ans = set()
    for p in partitions(xs):
        if len(p) < 2:
            continue
        for children in product(*(all_trees(tuple(sorted(b))) for b in p)):
            ans.add(tuple(sorted(children, key=repr)))
    return tuple(sorted(ans, key=repr))


def descendants(t):
    if isinstance(t, int):
        return frozenset([t])
    return frozenset().union(*(descendants(c) for c in t))


def clusters(t):
    if isinstance(t, int):
        return frozenset([frozenset([t])])
    return frozenset([descendants(t)]).union(*(clusters(c) for c in t))


def binary(t):
    return isinstance(t, int) or (len(t) == 2 and all(binary(c) for c in t))


def state_cost(t, ones):
    """Return costs conditioned on 0 and 1 at this vertex."""
    if isinstance(t, int):
        return (10**6, 0) if t in ones else (0, 10**6)
    child = [state_cost(c, ones) for c in t]
    return tuple(sum(min(pair[s], pair[1-s] + 1) for pair in child) for s in (0, 1))


def fitch(t, ones):
    zero, one = state_cost(t, ones)
    return min(zero, one + 1)  # explicit state-0 outgroup edge


def parse_newick(s, names):
    """Separate parser checks the implementation's delivered tree strings."""
    toks = re.findall(r"'(?:''|[^'])*'|[(),;]", s)
    assert "".join(toks) == s
    idx = 0
    def visit():
        nonlocal idx
        tok = toks[idx]
        idx += 1
        if tok != '(':
            assert tok.startswith("'") and tok.endswith("'")
            return names.index(tok[1:-1].replace("''", "'"))
        children = [visit()]
        while toks[idx] == ',':
            idx += 1
            children.append(visit())
        assert toks[idx] == ')'
        idx += 1
        return tuple(children)
    ans = visit()
    assert toks[idx:] == [';']
    return ans


def data_from_weights(n, edges, weights, query_sets):
    names = [f"t{i}" for i in range(n)]
    return {"taxa": names,
            "sources": [{"weight": str(w), "cherries": [[names[a], names[b]]]} for (a, b), w in zip(edges, weights) if w],
            "queries": [[names[x] for x in sorted(C)] for C in query_sets]}


def run():
    rng = random.Random(3092026)
    report = {"tree_counts": {}, "literal_pair_scores": 0, "weighted_profiles": 0,
              "clade_queries": 0, "binary_consensus_profiles": 0,
              "exclusion_queries": 0, "delivered_tree_checks": 0}
    for n in range(3, 7):
        trees = all_trees(tuple(range(n)))
        expected = {3: 4, 4: 26, 5: 236, 6: 2752}[n]
        assert len(trees) == expected
        clades = [clusters(t) for t in trees]
        binary_ids = [i for i, t in enumerate(trees) if binary(t)]
        assert len(binary_ids) == {3: 3, 4: 15, 5: 105, 6: 945}[n]
        edges = tuple(combinations(range(n), 2))
        paircost = [[fitch(t, e) for e in edges] for t in trees]
        for i, t in enumerate(trees):
            for j, e in enumerate(edges):
                assert paircost[i][j] == (1 if frozenset(e) in clades[i] else 2)
                report["literal_pair_scores"] += 1
        query_sets = [frozenset(C) for k in range(2, n) for C in combinations(range(n), k)]
        with_ids = {C: [i for i, H in enumerate(clades) if C in H] for C in query_sets}
        binary_with = {C: [i for i in with_ids[C] if i in set(binary_ids)] for C in query_sets}
        if n <= 4:
            profiles = product(range(3), repeat=len(edges))
        else:
            profiles = [tuple(Fraction(rng.randrange(7), rng.randrange(1, 6)) for _ in edges)
                        for _ in range(20 if n == 5 else 8)]
        count = 0
        for weights in profiles:
            weights = tuple(Fraction(w) for w in weights)
            data = data_from_weights(n, edges, weights, query_sets)
            result = solve_data(data)
            names = data["taxa"]
            values = [sum((w * c for w, c in zip(weights, row)), Fraction(0)) for row in paircost]
            optimum = min(values)
            assert min(values[i] for i in binary_ids) == optimum
            assert Fraction(result["minimum_mrp_score"]) == optimum
            optimal_ids = [i for i, v in enumerate(values) if v == optimum]
            binary_optimal = [i for i in binary_ids if values[i] == optimum]
            forced = set(clades[optimal_ids[0]]).intersection(*(clades[i] for i in optimal_ids))
            forced_binary = set(clades[binary_optimal[0]]).intersection(*(clades[i] for i in binary_optimal))
            forced = {C for C in forced if 2 <= len(C) < n}
            forced_binary = {C for C in forced_binary if 2 <= len(C) < n}
            delivered_forced = {frozenset(names.index(x) for x in pair) for pair in result["forced_cherries"]}
            assert forced == forced_binary == delivered_forced
            def check_binary(text, expected_score):
                tree = parse_newick(text, names)
                assert binary(tree) and descendants(tree) == frozenset(range(n))
                assert text.count(",") == n - 1
                assert sum(w*fitch(tree, e) for w,e in zip(weights, edges)) == expected_score
                report["delivered_tree_checks"] += 1
                return clusters(tree)

            consensus = parse_newick(result["strict_consensus"], names)
            assert clusters(consensus) == forced | {frozenset(range(n))} | {frozenset([i]) for i in range(n)}
            check_binary(result["binary_optimal_tree"], optimum)
            delivered = parse_newick(result["optimal_tree"], names)
            assert descendants(delivered) == frozenset(range(n))
            assert sum((w * fitch(delivered, e) for e, w in zip(edges, weights)), Fraction(0)) == optimum
            report["delivered_tree_checks"] += 1
            for C, query in zip(query_sets, result["queries"], strict=True):
                constrained = min(values[i] for i in with_ids[C])
                assert min(values[i] for i in binary_with[C]) == constrained
                assert Fraction(query["minimum_score_with_clade"]) == constrained
                assert Fraction(query["forcing_penalty"]) == constrained - optimum
                assert query["possible_in_an_optimum"] == (constrained == optimum)
                assert query["forced_in_every_optimum"] == (C in forced)
                witness = parse_newick(query["best_tree_with_clade"], names)
                assert descendants(witness) == frozenset(range(n)) and C in clusters(witness)
                assert sum((w * fitch(witness, e) for e, w in zip(edges, weights)), Fraction(0)) == constrained
                report["clade_queries"] += 1
                report["delivered_tree_checks"] += 1
                assert C in check_binary(query["binary_tree_with_clade"], constrained)
                excluding = min(v for H, v in zip(clades, values) if C not in H)
                binary_excluding = min(values[i] for i in binary_ids if C not in clades[i])
                assert excluding == binary_excluding == Fraction(query["minimum_score_without_clade"])
                assert Fraction(query["exclusion_penalty"]) == excluding - optimum
                assert C not in check_binary(query["binary_tree_without_clade"], excluding)
                report["exclusion_queries"] += 1
            report["weighted_profiles"] += 1
            report["binary_consensus_profiles"] += 1
            count += 1
        report["tree_counts"][str(n)] = {"all": len(trees), "binary": len(binary_ids), "profiles": count}
    example = json.loads((Path(__file__).parent / 'example.json').read_text())
    result = solve_data(example)
    assert result["minimum_mrp_score"] == "11"
    assert result["forced_cherries"] == [["a", "c"], ["b", "d"]]
    assert result["queries"][0]["forcing_penalty"] == "1/2"
    assert result["queries"][2]["possible_in_an_optimum"]
    assert not result["queries"][2]["forced_in_every_optimum"]
    names, aggregate, _ = parse_profile(example)
    for t in all_trees(tuple(range(len(names)))):
        expanded = sum((Fraction(s["weight"]) * fitch(t, [names.index(x) for x in e])
                        for s in example["sources"] for e in s["cherries"]), Fraction(0))
        compressed = sum((w * fitch(t, e) for e, w in aggregate.items()), Fraction(0))
        assert expanded == compressed
    report["source_column_aggregation_checks"] = len(all_trees(tuple(range(len(names)))))
    invalid = [
        {"taxa": ["a", "b", "c"], "sources": [{"weight": True, "cherries": [["a", "b"]]}]},
        {"taxa": ["a", "b", "c"], "sources": [{"cherries": ["ab"]}]},
        {"taxa": ["a", "b", "c"], "queries": ["ab"]},
        {"taxa": ["a", "b", "c"], "sources": [{"weight": -1, "cherries": [["a", "b"]]}]},
        {"taxa": ["a", "b", "c"], "sources": [{"cherries": [["a", "b"], ["a", "c"]]}]},
        {"taxa": ["a", "b", "c"], "sources": [{"weight": 0.1, "cherries": [["a", "b"]]}]},
    ]
    for data in invalid:
        try:
            parse_profile(data)
        except ValueError:
            pass
        else:
            raise AssertionError("Invalid profile accepted")
    report["input_rejection_checks"] = len(invalid)
    report["verification"] = "Exact Python checks passed"
    return report


if __name__ == '__main__':
    report = run()
    (Path(__file__).parent / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))
