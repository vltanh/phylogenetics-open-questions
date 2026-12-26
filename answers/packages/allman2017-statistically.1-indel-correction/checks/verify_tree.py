#!/usr/bin/env python3
"""Independent exact literal-string checks of arbitrary-tree moment recovery.

Every transition explicitly emits strings. Fork expectations are calculated by
finite conditioning and summation, not by the moment formulas being tested.
This avoids enumerating the Cartesian product of all leaf outputs while still
integrating every relevant string and shared ancestral state exactly.
"""
from __future__ import annotations

from collections import defaultdict
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

from tree_reconstruct import reconstruct

COUNTERS = defaultdict(int)


@lru_cache(None)
def transition(word, params):
    p, rho, u = params
    states = {(): F(1)}
    for original in word:
        emitted = defaultdict(F)
        for keep, insert, noise, fresh in product((0, 1), repeat=4):
            weight = (p if keep else 1-p) * (u if insert else 1-u)
            weight *= ((1+rho)/2 if noise else (1-rho)/2) / 2
            letters = ((1 if fresh else -1,) if insert else ())
            if keep:
                letters += (original * (1 if noise else -1),)
            emitted[letters] += weight
        next_states = defaultdict(F)
        for left, a in states.items():
            for right, b in emitted.items():
                if a and b:
                    next_states[left + right] += a * b
        states = dict(next_states)
    assert sum(states.values()) == 1
    COUNTERS["distinct_transition_calls"] += 1
    COUNTERS["weighted_emitted_strings"] += len(states)
    return tuple(states.items())


def features(word):
    length, sign_sum = len(word), sum(word)
    return (F(length), F(sign_sum), F(sign_sum * sign_sum - length, 2),
            F(length * sign_sum))


def check_case(name, children, edge, root_length):
    root = "root"
    parent = {c: v for v, cs in children.items() for c in cs}
    leaves = sorted(v for v, cs in children.items() if not cs)
    laws = {root: {word: F(1, 2**root_length)
                   for word in product((-1, 1), repeat=root_length)}}

    def propagate(v):
        for c in children[v]:
            law = defaultdict(F)
            for word, mass in laws[v].items():
                for output, probability in transition(word, edge[v, c]):
                    law[output] += mass * probability
            laws[c] = dict(law)
            assert sum(law.values()) == 1
            propagate(c)
    propagate(root)

    def ancestors(v):
        answer = [v]
        while v in parent:
            v = parent[v]
            answer.append(v)
        return answer

    def lca(i, j):
        above_j = set(ancestors(j))
        return next(v for v in ancestors(i) if v in above_j)

    @lru_cache(None)
    def descendant(v, leaf, word):
        if v == leaf:
            return features(word)
        child = next(c for c in children[v] if c in ancestors(leaf))
        result = [F(0)] * 4
        for output, probability in transition(word, edge[v, child]):
            value = descendant(child, leaf, output)
            for k in range(4):
                result[k] += probability * value[k]
        return tuple(result)

    mean = {v: sum(probability * len(word) for word, probability in law.items())
            for v, law in laws.items()}
    var = {v: sum(probability * len(word)**2 for word, probability in law.items()) - mean[v]**2
           for v, law in laws.items()}

    # Check each edge regression on every actually reached input string.
    for (v, child), (p, rho, u) in edge.items():
        alpha, growth = p*rho, p+u
        for word in laws[v]:
            observed = [F(0)] * 4
            for output, probability in transition(word, (p, rho, u)):
                for k, value in enumerate(features(output)):
                    observed[k] += probability * value
            length, s, q, t = features(word)
            expected = (growth*length, alpha*s, alpha**2*q,
                        alpha*(growth*t+(1-p)*s))
            assert tuple(observed) == expected, (name, v, child, word, observed, expected)
            COUNTERS["edge_regression_checks"] += 1

    data = dict(leaves=leaves, mean_length={i: str(mean[i]) for i in leaves}, pairs=[])
    for i, j in combinations(leaves, 2):
        v = lca(i, j)
        moments = dict(ll=F(0), ss=F(0), qq=F(0), ts=F(0), st=F(0))
        for word, probability in laws[v].items():
            a, b = descendant(v, i, word), descendant(v, j, word)
            moments["ll"] += probability*a[0]*b[0]
            moments["ss"] += probability*a[1]*b[1]
            moments["qq"] += probability*a[2]*b[2]
            moments["ts"] += probability*a[3]*b[1]
            moments["st"] += probability*a[1]*b[3]
            COUNTERS["conditional_fork_records"] += 1
        r = (moments["ll"]-mean[i]*mean[j])/(mean[i]*mean[j])
        recovered_m = 1/(1+r-2*moments["qq"]/moments["ss"]**2)
        assert r == var[v]/mean[v]**2
        assert recovered_m == mean[v]
        data["pairs"].append(dict(leaves=[i, j], **{k: str(x) for k, x in moments.items()}))
        COUNTERS["pair_moment_checks"] += 1

    recovered = reconstruct(data)
    assert recovered["ancestral_length"] == root_length

    def clades(tree, v):
        if not tree[v]:
            return frozenset((v,))
        return frozenset().union(*(clades(tree, c) for c in tree[v]))

    quotient, quotient_edge = deepcopy(children), dict(edge)
    while True:
        pure = next(((v, c) for v, cs in quotient.items() for c in cs
                     if quotient[c] and quotient_edge[v, c][0] == 1 and
                     quotient_edge[v, c][2] == 0), None)
        if pure is None:
            break
        v, c = pure
        quotient[v].remove(c)
        for grandchild in quotient[c]:
            quotient[v].append(grandchild)
            quotient_edge[v, grandchild] = quotient_edge.pop((c, grandchild))
        quotient_edge.pop((v, c))
        del quotient[c]
        COUNTERS["contracted_pure_internal_edges"] += 1
    true_by_clade = {clades(quotient, v): v for v in quotient}
    mapping = {v: true_by_clade[clades(recovered["children"], v)]
               for v in recovered["children"]}
    assert len(mapping) == len(quotient)
    for recovered_edge in recovered["indel_edges"]:
        e = (mapping[recovered_edge["parent"]], mapping[recovered_edge["child"]])
        assert F(recovered_edge["survival"]) == quotient_edge[e][0]
        assert F(recovered_edge["insertion"]) == quotient_edge[e][2]
        COUNTERS["recovered_indel_parameters"] += 2
    for row in recovered["substitution_paths"]:
        i, j = row["leaves"]
        v = lca(i, j)
        actual = F(1)
        for leaf in (i, j):
            while leaf != v:
                actual *= edge[parent[leaf], leaf][1]
                leaf = parent[leaf]
        assert F(row["rho_product"]) == actual
        COUNTERS["recovered_substitution_paths"] += 1
    # Compare unrooted split/weight maps, independently of algorithmic node IDs.
    graph = {v: set(cs) | ({parent[v]} if v in parent else set())
             for v, cs in children.items()}
    weights = {frozenset((a, b)): (rho**2, p**2*rho**2/(p+u))
               for (a, b), (p, rho, u) in edge.items()}
    if len(children[root]) == 2:
        a, b = children[root]
        wa, wb = weights.pop(frozenset((root, a))), weights.pop(frozenset((root, b)))
        graph[a].remove(root)
        graph[b].remove(root)
        graph[a].add(b)
        graph[b].add(a)
        del graph[root]
        weights[frozenset((a, b))] = (wa[0]*wb[0], wa[1]*wb[1])
    while True:
        identity = next(((a, b) for a in graph for b in graph[a]
                         if a not in leaves and b not in leaves and
                         weights[frozenset((a, b))][1] == 1), None)
        if identity is None:
            break
        a, b = identity
        graph[a].remove(b)
        graph[b].remove(a)
        weights.pop(frozenset((a, b)))
        for neighbor in tuple(graph[b]):
            graph[neighbor].remove(b)
            graph[neighbor].add(a)
            graph[a].add(neighbor)
            weights[frozenset((a, neighbor))] = weights.pop(frozenset((b, neighbor)))
        del graph[b]
        COUNTERS["contracted_identity_internal_edges"] += 1

    def split_key(tree, a, b):
        side, stack = set(), [(a, b)]
        while stack:
            at, previous = stack.pop()
            if at in leaves:
                side.add(at)
            stack.extend((nxt, at) for nxt in tree[at] - {previous})
        return min(tuple(sorted(side)), tuple(sorted(set(leaves) - side)))

    true_weights = {split_key(graph, a, b): value for pair, value in weights.items()
                    for a, b in [tuple(pair)]}
    inferred_graph = defaultdict(set)
    for row in recovered["substitution_edges"]:
        a, b = row["vertices"]
        inferred_graph[a].add(b)
        inferred_graph[b].add(a)
    inferred_weights = {}
    for row in recovered["substitution_edges"]:
        a, b = row["vertices"]
        inferred_weights[split_key(inferred_graph, a, b)] = (
            F(row["rho_squared"]), F(row["normalized_sign_weight"]))
        COUNTERS["recovered_substitution_edges"] += 1
    assert inferred_weights == true_weights, (name, inferred_weights, true_weights)
    COUNTERS["tree_reconstructions"] += 1
    return dict(name=name, leaves=len(leaves), edges=len(edge), root_length=root_length,
                root_degree=len(children[root]), moment_data=data, reconstruction=recovered)


def main():
    star = {"root": ["a", "b", "c"], "a": [], "b": [], "c": []}
    balanced = {"root": ["v", "w"], "v": ["a", "b"], "w": ["c", "d"],
                "a": [], "b": [], "c": [], "d": []}
    caterpillar = {"root": ["a", "v"], "v": ["b", "w"], "w": ["c", "d"],
                   "a": [], "b": [], "c": [], "d": []}
    multifurcating = {"root": ["a", "b", "v"], "v": ["c", "d", "e"],
                      **{x: [] for x in "abcde"}}
    settings = [(F(3, 4), F(2, 3), F(1, 3)),
                (F(2, 3), F(3, 4), F(1, 4)),
                (F(1, 2), F(4, 5), F(1, 3)),
                (F(4, 5), F(1), F(0)),
                (F(1), F(3, 5), F(1, 4)),
                (F(1), F(1), F(0))]
    results = []
    cases = [("star-one", star, 1), ("star-two", star, 2),
             ("balanced-one", balanced, 1), ("balanced-two", balanced, 2),
             ("caterpillar", caterpillar, 1), ("multifurcating", multifurcating, 1)]
    for index, (name, tree, m) in enumerate(cases):
        edge = {}
        for number, (v, child) in enumerate((v, c) for v, cs in tree.items() for c in cs):
            params = settings[(number+index) % len(settings)]
            if tree[child] and params == settings[-1]:
                params = settings[0]
            edge[v, child] = params
        results.append(check_case(name, tree, edge, m))
        print(f"PASS {name}", flush=True)

    # Insertion probability one is allowed, including deterministic doubling.
    boundary_edge = {
        ("root", "v"): (F(3, 4), F(2, 3), F(1)),
        ("root", "w"): (F(1), F(3, 4), F(1, 4)),
        ("v", "a"): (F(1), F(1, 2), F(1)),
        ("v", "b"): (F(1), F(1), F(0)),
        ("w", "c"): (F(1, 2), F(3, 4), F(1)),
        ("w", "d"): (F(1), F(1), F(1)),
    }
    results.append(check_case("unit-insertion-internal-and-pendant", balanced, boundary_edge, 1))
    print("PASS unit-insertion-internal-and-pendant", flush=True)
    deterministic_edge = {
        ("root", "a"): (F(1), F(1, 2), F(1)),
        ("root", "b"): (F(1), F(3, 4), F(1)),
        ("root", "c"): (F(1), F(1), F(0)),
    }
    results.append(check_case("deterministic-pendant-doubling", star, deterministic_edge, 2))
    print("PASS deterministic-pendant-doubling", flush=True)
    COUNTERS["unit_insertion_boundary_cases"] += 2

    # Zero-variance internal edges: pure substitution is contracted only for the
    # indel inverse, while deterministic doubling is distinguished by node mean.
    pure_edges = {(v, c): (F(1), F((number % 3)+1, (number % 3)+2), F(0))
                  for number, (v, c) in enumerate((v, c) for v, cs in balanced.items() for c in cs)}
    mixed_edges = dict(pure_edges)
    mixed_edges["root", "w"] = (F(3, 4), F(2, 3), F(1, 4))
    mixed_edges["v", "a"] = (F(1, 2), F(3, 4), F(1, 3))
    doubling_edges = dict(pure_edges)
    doubling_edges["root", "v"] = (F(1), F(1, 2), F(1))
    identity_edges = dict(pure_edges)
    identity_edges["root", "v"] = identity_edges["root", "w"] = (F(1), F(1), F(0))
    pure_chain = {(v, c): (F(1), F(3, 4), F(0))
                  for v, cs in caterpillar.items() for c in cs}
    double_chain = dict(pure_chain)
    double_chain["root", "v"] = double_chain["v", "w"] = (F(1), F(2, 3), F(1))
    identity_star = {(v, c): (F(1), F(1), F(0)) for v, cs in star.items() for c in cs}
    degenerate_cases = [
        ("all-pure-substitution-balanced", balanced, pure_edges, 2),
        ("mixed-pure-and-active-internal", balanced, mixed_edges, 1),
        ("deterministic-internal-doubling", balanced, doubling_edges, 1),
        ("full-identity-internal-contraction", balanced, identity_edges, 1),
        ("pure-substitution-internal-chain", caterpillar, pure_chain, 1),
        ("deterministic-internal-doubling-chain", caterpillar, double_chain, 1),
        ("all-identity-zero-metric", star, identity_star, 1),
    ]
    for name, tree, params, m in degenerate_cases:
        results.append(check_case(name, tree, params, m))
        print(f"PASS {name}", flush=True)
    COUNTERS["zero_variance_internal_or_zero_metric_cases"] += len(degenerate_cases)

    # Changing the two binary-root correlations while preserving their product
    # gives identical selected moments; all individual indel parameters persist.
    first_edge = {(v, c): settings[number % 3]
                  for number, (v, c) in enumerate((v, c) for v, cs in balanced.items() for c in cs)}
    first_edge["root", "v"] = (F(3, 4), F(1, 2), F(1, 3))
    first_edge["root", "w"] = (F(2, 3), F(3, 4), F(1, 4))
    second_edge = dict(first_edge)
    second_edge["root", "v"] = (F(3, 4), F(3, 4), F(1, 3))
    second_edge["root", "w"] = (F(2, 3), F(1, 2), F(1, 4))
    first = check_case("binary-root-gauge-a", balanced, first_edge, 1)
    second = check_case("binary-root-gauge-b", balanced, second_edge, 1)
    assert first["moment_data"] == second["moment_data"]
    results += [first, second]
    COUNTERS["binary_root_gauge_checks"] += 1

    # A deliberately incompatible four-leaf star has plausible witness triples
    # but one correlation that fails the recovered edge factorization.
    bad = dict(leaves=list("abcd"), mean_length={i: "3/4" for i in "abcd"}, pairs=[])
    for i, j in combinations("abcd", 2):
        c = F(1, 20) if (i, j) == ("c", "d") else F(1, 16)
        bad["pairs"].append(dict(leaves=[i,j], ll="9/16", ss=str(c), qq="0",
                                 ts=str(F(5,4)*c), st=str(F(5,4)*c)))
    try:
        reconstruct(bad)
    except ValueError as error:
        assert "do not factor" in str(error)
        COUNTERS["incompatible_factorization_rejections"] += 1
    else:
        raise AssertionError("nonfactorable substitution moments were accepted")

    # Root-to-v is inferred using its least descendant a. Perturb the unused
    # root-to-b intercept consistently across its c,d outgroups, leaving the
    # local v-to-b intercept and all pair correlations unchanged. Witness-only
    # validation misses this error; complete path composition must reject it.
    bad_intercept = deepcopy(results[2]["moment_data"])
    for row in bad_intercept["pairs"]:
        i, j = row["leaves"]
        if i == "b" and j in {"c", "d"}:
            row["ts"] = str(F(row["ts"]) + F(row["ss"]) / 7)
        if j == "b" and i in {"c", "d"}:
            row["st"] = str(F(row["st"]) + F(row["ss"]) / 7)
    try:
        reconstruct(bad_intercept)
    except ValueError as error:
        assert "mixed moments do not compose" in str(error)
        COUNTERS["incompatible_intercept_rejections"] += 1
    else:
        raise AssertionError("noncomposing mixed path intercepts were accepted")

    summary = dict(result="PASS", arithmetic="exact fractions from literal emitted strings",
                   counts=dict(COUNTERS),
                   cases=[{k: v for k, v in row.items() if k not in {"moment_data", "reconstruction"}}
                          for row in results])
    here = Path(__file__).resolve().parent
    (here / "tree_results.json").write_text(json.dumps(summary, indent=2)+"\n")
    (here / "tree_example_moments.json").write_text(json.dumps(results[3]["moment_data"], indent=2)+"\n")
    (here / "tree_example_reconstruction.json").write_text(json.dumps(results[3]["reconstruction"], indent=2)+"\n")
    quotient_example = next(row for row in results if row["name"] == "mixed-pure-and-active-internal")
    (here / "tree_quotient_example_moments.json").write_text(json.dumps(quotient_example["moment_data"], indent=2)+"\n")
    (here / "tree_quotient_example_reconstruction.json").write_text(json.dumps(quotient_example["reconstruction"], indent=2)+"\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
