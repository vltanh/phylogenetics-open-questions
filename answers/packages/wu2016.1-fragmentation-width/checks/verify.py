"""Exact comparison with labelled ancestral configurations and partial fractions."""

import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from algorithm import (
    Population,
    apply_count_plan,
    assembly_plan,
    components,
    from_topology,
    graft_factor,
    history_weight,
    leaves,
    nodes,
    probability,
)


@cache
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    result = []
    for mask in range(1 << len(rest)):
        left = (first,) + tuple(x for i, x in enumerate(rest) if mask >> i & 1)
        right = tuple(x for i, x in enumerate(rest) if not mask >> i & 1)
        if right:
            result.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(result)


@cache
def partial_fraction(a, b, x):
    return sum(
        (
            Q(x) ** comb(j, 2)
            / prod(comb(k, 2) - comb(j, 2) for k in range(b, a + 1) if k != j)
            for j in range(b, a + 1)
        ),
        Q(0),
    )


def ordinary(gene, species, mapping=None):
    """Track sets of actual gene nodes and enumerate sibling pair events."""
    mapping = mapping or {x: x for x in leaves(gene)}
    internals = [t for t in nodes(gene) if not isinstance(t, str)]

    def advance(table, survival, root):
        out = defaultdict(Q)
        for entering, mass in table.items():
            configurations = {entering: 1}
            n = len(entering)
            for k in range(n, 0, -1):
                for configuration, multiplicity in configurations.items():
                    if root:
                        if k == 1:
                            out[configuration] += (
                                mass * multiplicity / prod(comb(j, 2) for j in range(2, n + 1))
                            )
                    else:
                        out[configuration] += (
                            mass * multiplicity * partial_fraction(n, k, survival)
                        )
                new = defaultdict(int)
                for configuration, multiplicity in configurations.items():
                    for node in internals:
                        if node[0] in configuration and node[1] in configuration:
                            new[(configuration - {node[0], node[1]}) | {node}] += multiplicity
                configurations = new
        return {key: value for key, value in out.items() if value}

    def recurse(pop, root=False):
        if pop.children is None:
            table = {frozenset(g for g, s in mapping.items() if s == pop.name): Q(1)}
        else:
            left, right = recurse(pop.children[0]), recurse(pop.children[1])
            table = defaultdict(Q)
            for F, p in left.items():
                for H, q in right.items():
                    table[F | H] += p * q
        output = advance(table, pop.survival, root)
        return output.get(frozenset([gene]), Q(0)) if root else output

    return recurse(species, True)


def verify_assembly(gene, species, mapping=None):
    mapping = mapping or {x: x for x in leaves(gene)}
    checked = 0

    def recurse(pop):
        nonlocal checked
        present = frozenset(g for g, s in mapping.items() if s in pop.taxa())
        target = components(gene, present)
        if pop.children is not None:
            old = recurse(pop.children[0]) + recurse(pop.children[1])
            plan = assembly_plan(old, target, gene)
            for r in product(*(range(1, len(leaves(c)) + 1) for c in old)):
                direct = [graft_factor(c, dict(zip(old, r))) for c in target]
                expected = (tuple(x[0] for x in direct), prod(x[1] for x in direct))
                assert apply_count_plan(plan, r) == expected
                checked += 1
        return target

    recurse(species)
    return checked


def run():
    scalar_count = 0
    for x in (Q(0), Q(1), Q(1, 2), Q(2, 3)):
        for a in range(1, 13):
            for b in range(1, a + 1):
                direct = partial_fraction(a, b, x)
                assert history_weight(a, b, x) == direct
                scalar_count += 1
    pair_count = 0
    norm_count = 0
    assembly_count = 0
    for n in range(2, 6):
        alltrees = trees(tuple(str(i) for i in range(n)))
        for species_topology in alltrees:
            species = from_topology(species_topology)
            total = Q(0)
            for gene in alltrees:
                p, _ = probability(gene, species)
                assert p == ordinary(gene, species), (gene, species_topology, p)
                total += p
                pair_count += 1
                assembly_count += verify_assembly(gene, species)
            assert total == 1, (species_topology, total)
            norm_count += 1
        print(f"Exact agreement on labelled pairs through {n} leaves", flush=True)

    mapping = {str(i): str(i // 2) for i in range(6)}
    species = from_topology((("0", "1"), "2"))
    for gene in trees(tuple(str(i) for i in range(6)))[::9]:
        p, _ = probability(gene, species, mapping)
        assert p == ordinary(gene, species, mapping)
        pair_count += 1
        assembly_count += verify_assembly(gene, species, mapping)

    # Heterogeneous finite, zero-duration, and infinite limiting branches.
    for survival in (Q(0), Q(1), Q(1, 3), Q(2, 3)):
        species = Population(
            children=(
                Population(
                    children=(
                        Population(name="0", survival=Q(1, 3)),
                        Population(name="1", survival=Q(2, 3)),
                    ),
                    survival=survival,
                ),
                Population(name="2", survival=Q(1)),
            ),
            survival=Q(1, 2),
        )
        for gene in trees(tuple(str(i) for i in range(6)))[::63]:
            p, _ = probability(gene, species, mapping)
            assert p == ordinary(gene, species, mapping)
            pair_count += 1

    # A direct known three-lineage check, separate from the oracle.
    species = from_topology((("A", "B"), "C"), Q(1, 2))
    assert probability((("A", "B"), "C"), species)[0] == Q(2, 3)
    assert probability((("A", "C"), "B"), species)[0] == Q(1, 6)
    assert probability((("B", "C"), "A"), species)[0] == Q(1, 6)

    result = {
        "status": "passed",
        "exact_probability_comparisons": pair_count,
        "normalization_checks": norm_count,
        "assembly_state_checks": assembly_count,
        "scalar_branch_checks": scalar_count,
        "arithmetic": "fractions.Fraction",
    }
    print(json.dumps(result, indent=2))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    result = run()
    if len(sys.argv) > 1:
        Path(sys.argv[1]).write_text(json.dumps(result, indent=2) + "\n")
