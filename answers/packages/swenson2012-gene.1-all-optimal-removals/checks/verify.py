#!/usr/bin/env python3
"""Exhaustive small instances plus independent restricted-tree reconciliation.

The reference checker first suppresses empty/unary gene nodes and computes LCAs
as smallest containing species clades. It does not call the search witness code.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import random

from solve import Instance, bits, enumerate_solutions, sample_solution


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((left, right) for k in range(1, n)
        for left in shapes(k) for right in shapes(n - k))


def labelled(shape, labels):
    iterator = iter(enumerate(labels))
    def build(tree):
        if tree is None:
            index, label = next(iterator)
            return {"leaf": str(index), "species": label}
        return [build(tree[0]), build(tree[1])]
    return build(shape)


def independent_feasible(instance, deleted):
    species_clades = [{name for name, bit in instance.species_index.items()
        if node.mask & (1 << bit)} for node in instance.species]
    def lca(labels):
        return min((clade for clade in species_clades if labels <= clade), key=len)
    def restrict(index):
        node = instance.genes[index]
        if node.leaf is not None:
            return None if deleted & node.mask else instance.labels[node.leaf]
        left, right = map(restrict, node.children)
        if left is None:
            return right
        if right is None:
            return left
        return left, right
    def reconcile(tree):
        if tree is None:
            return set(), True
        if isinstance(tree, str):
            return {tree}, True
        left, good_left = reconcile(tree[0])
        right, good_right = reconcile(tree[1])
        labels = left | right
        duplication = lca(labels) == lca(left) or lca(labels) == lca(right)
        return labels, good_left and good_right and (not duplication or bool(left & right))
    return all(reconcile(restrict(root))[1] for root in instance.gene_roots)


def check_instance(instance, thorough=False):
    feasible = []
    witnesses = {}
    for deleted in range(instance.universe + 1):
        expected = independent_feasible(instance, deleted)
        witness = instance.witness(deleted)
        assert (witness is None) == expected
        assert instance.certificate_feasible(deleted) == expected
        if expected:
            feasible.append(deleted)
        elif thorough:
            witnesses[deleted] = witness
    optimum = min(D.bit_count() for D in feasible)
    expected = {D for D in feasible if D.bit_count() == optimum}
    k, result = instance.solve()
    actual_list = list(enumerate_solutions(result))
    assert k == optimum
    assert len(actual_list) == len(set(actual_list))  # no global duplicate filter
    assert set(actual_list) == expected
    assert result.count == len(expected) <= 3 ** k
    score = max(instance.bootstrap_score(D) for D in expected)
    best = {D for D in expected if instance.bootstrap_score(D) == score}
    assert result.best_score == score
    assert set(enumerate_solutions(result, True)) == best
    assert result.best_count == len(best)
    for seed in range(3):
        assert sample_solution(result, random.Random(seed)) in expected
        assert sample_solution(result, random.Random(seed), True) in best
    witness_checks = 0
    if thorough:
        for E, triple in witnesses.items():
            assert len(set(triple)) == 3
            hit = sum(1 << x for x in triple)
            for D in feasible:
                if E & ~D == 0:
                    assert hit & D
                    witness_checks += 1
    return instance.universe + 1, len(expected), witness_checks


def combine(trees):
    result = trees[0]
    for tree in trees[1:]:
        result = [result, tree]
    return result


def main():
    cases = states = outputs = witness_checks = 0
    for n in range(1, 6):
        for shape in shapes(n):
            for labels in product("abc", repeat=n):
                instance = Instance({"species": [["a", "b"], "c"],
                    "gene": labelled(shape, labels)})
                c, o, w = check_instance(instance)
                cases += 1
                states += c
                outputs += o
                witness_checks += w
    rng = random.Random(20261129)
    for _ in range(160):
        n = rng.randrange(5, 9)
        labels = [rng.choice("abcd") for _ in range(n)]
        instance = Instance({"species": [["a", "b"], ["c", "d"]],
            "gene": labelled(rng.choice(shapes(n)), labels)})
        c, o, w = check_instance(instance, thorough=True)
        cases += 1
        states += c
        outputs += o
        witness_checks += w
    # An apparent duplication can become NAD after further leaf deletion.
    nonhereditary = Instance({"species": [["a", "b"], ["c", "d"]],
        "gene": [[["a", "b"], "c"], ["a", "d"]]})
    assert independent_feasible(nonhereditary, 0)
    assert not independent_feasible(nonhereditary, (1 << 0) | (1 << 3))
    assert nonhereditary.witness((1 << 0) | (1 << 3)) is not None
    # The support tie break changes the choice while preserving the optimum k.
    example = Instance(json.loads((Path(__file__).parent / "example.json").read_text()))
    k, result = example.solve()
    assert k == 1 and result.count == 3
    assert result.best_score == Fraction(19, 20) and result.best_count == 1
    assert example.names_of(next(enumerate_solutions(result, True))) == ["c"]
    # Sharpness holds for arbitrary k; test both a forest and a single tree.
    sharp = []
    for k in range(1, 8):
        species = [[[f"a{i}", f"c{i}"], f"b{i}"] for i in range(k)]
        genes = [[[f"a{i}", f"b{i}"], f"c{i}"] for i in range(k)]
        for forest in (False, True):
            data = {"species": combine(species)}
            data["genes" if forest else "gene"] = genes if forest else combine(genes)
            instance = Instance(data)
            found, result = instance.solve()
            solutions = list(enumerate_solutions(result))
            assert found == k and result.count == 3 ** k
            assert len(solutions) == len(set(solutions)) == 3 ** k
            assert all(D.bit_count() == k for D in solutions)
            sharp.append({"k": k, "forest": forest, "count": result.count})
    receipt = {"status": "passed", "general_instances": cases,
        "deletion_states": states, "optimum_outputs_compared": outputs,
        "persistent_witness_completions": witness_checks,
        "sharpness_cases": sharp, "nonheredity_certificate": "passed",
        "bootstrap_tie_example": "passed", "lean_compilation": "not run"}
    output = Path(__file__).parent / "verification.json"
    output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
