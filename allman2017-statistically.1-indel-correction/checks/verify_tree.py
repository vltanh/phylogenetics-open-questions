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

    true_by_clade = {clades(children, v): v for v in children}
    mapping = {v: true_by_clade[clades(recovered["children"], v)]
               for v in recovered["children"]}
    assert len(mapping) == len(children)
    for recovered_edge in recovered["indel_edges"]:
        e = (mapping[recovered_edge["parent"]], mapping[recovered_edge["child"]])
        assert F(recovered_edge["survival"]) == edge[e][0]
        assert F(recovered_edge["insertion"]) == edge[e][2]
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
    for row in recovered["substitution_edges"]:
        a, b = [mapping[v] for v in row["vertices"]]
        if row["merges_root_edges"]:
            actual = edge[root, a][1] * edge[root, b][1]
        else:
            actual = edge[(a, b) if (a, b) in edge else (b, a)][1]
        assert F(row["rho_squared"]) == actual**2
        COUNTERS["recovered_substitution_edges"] += 1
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

    # Insertion probability one is allowed by the count-moment inverse. An
    # internal edge still needs positive offspring variance; a pendant edge
    # may be deterministic (p=u=1) and double every incoming sequence.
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
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
