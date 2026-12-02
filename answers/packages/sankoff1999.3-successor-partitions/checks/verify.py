"""Independent edge masks, source equations, and quartet identities."""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from successor_partitions import (compatible_partitions, configuration,
                                  configuration_probabilities, evaluate, falling,
                                  forest_partitions, invariant_basis, mobius_coefficients,
                                  partitions, quartet_pairings, quartet_scores, reconstruct_quartets,
                                  refines, successor_slots, topology_quartets)


FIVE = ((0, 5), (1, 5), (5, 6), (2, 6), (6, 7), (3, 7), (4, 7))
SIX_PATH = ((0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8),
            (8, 9), (4, 9), (5, 9))
SIX_BALANCED = ((0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (5, 8),
                (6, 9), (7, 9), (8, 9))

# The eleven linear forms printed in Section 4 and repeated in the 2000 chapter.
PRINTED = (
    "xyzyx -xyzyw -xyzzx xyzzw",
    "xyzyz -xyzyx -xyzwz xyzwx",
    "xyzxy -xyzxw -xyzzy xyzzw",
    "xyzxz -xyzxy -xyzwz xyzwy",
    "xyzzx -xyzzy -xyzwx xyzwy",
    "xxyxy -xxyyx xxyyz -xxyxz -xxyzy xxyzx",
    "xyyxy -xyyyx xyyyz -xyyzy -xyyxz xyyzx",
    "xyxxy -xyxyx xyxyz -xyxxz -xyxzy xyxzx",
    "xyxzy -xyxyz xyyxz -xyyzx xyzyw -xyzxw -xyzwy xyzwx",
    "xyxxy -xyxxz -xyxyy xyxzz -xyyyx xyyyz xyyxx -xyyzz xyzyy -xyzxx -xyzwy xyzwx",
    "xyxyy -xyxzz -xyyxx xyyzz -xyzyy xyzxx Kxyxzy -Kxyxzw -Kxyyzx Kxyyzw -Kxyzwy Kxyzwx",
)


def forest_by_masks(size, edges):
    result = defaultdict(F)
    vertices = {x for u, v, _ in edges for x in (u, v)}
    for kept in product((False, True), repeat=len(edges)):
        masses = [weight if active else 1 - weight
                  for (u, v, weight), active in zip(edges, kept)]
        mass = prod(masses)
        if not mass:
            continue
        state = {vertex: vertex for vertex in vertices}
        for (u, v, _), active in zip(edges, kept):
            if active:
                before = state[v]
                after = state[u]
                state = {node: after if label == before else label
                         for node, label in state.items()}
        result[configuration(state[i] for i in range(size))] += mass
    return dict(result)


def rank(rows):
    basis = []
    for row in rows:
        reduced = list(map(F, row))
        for pivot, existing in basis:
            if reduced[pivot]:
                ratio = reduced[pivot]
                reduced = [a - ratio * b for a, b in zip(reduced, existing)]
        pivot = next((i for i, a in enumerate(reduced) if a), None)
        if pivot is not None:
            basis.append((pivot, [a / reduced[pivot] for a in reduced]))
    return len(basis)


def printed_vectors(alphabet, permutation):
    for text in PRINTED:
        result = Counter()
        for raw in text.split():
            sign = -1 if raw.startswith("-") else 1
            term = raw.lstrip("-")
            if term.startswith("K"):
                sign *= alphabet
                term = term[1:]
            result[configuration(term[i] for i in permutation)] += sign
        yield result


def assert_printed():
    configs = partitions(5)
    supported = compatible_partitions(5, FIVE)
    counts = Counter()
    for size in (5, 6, 72):
        printed = list(printed_vectors(size, range(5)))
        orbit = []
        for a, b, swap in product((False, True), repeat=3):
            first, last = ((3, 4), (0, 1)) if swap else ((0, 1), (3, 4))
            order = first[::(-1 if a else 1)] + (2,) + last[::(-1 if b else 1)]
            orbit.extend(printed_vectors(size, order))
        assert rank([[row[p] for p in configs] for row in printed]) == 11
        assert rank([[row[p] for p in configs] for row in orbit]) == 14
        assert rank([[refines(q, p) for p in configs] for q in supported]) == 34
        for formula in orbit:
            for forest in supported:
                assert sum(c for pat, c in formula.items() if refines(forest, pat)) == 0
                counts["printed_formula_forest_identities"] += 1
    counts["five_leaf_printed_rank"] = 11
    counts["five_leaf_automorphism_orbit_rank"] = 14
    return counts


def project(partition, leaves):
    representative = {
        i: block for i in leaves for block in partition if block & (1 << i)
    }
    return configuration(representative[i] for i in leaves)


def assert_decompositions():
    counts = Counter()
    for size, topology, assumed_basis in (
        (5, FIVE, 18), (6, SIX_PATH, 114), (6, SIX_BALANCED, 114),
    ):
        invariants = invariant_basis(size, 72, topology)
        assert len(invariants) == assumed_basis
        for mode in range(3):
            weighted = tuple((u, v, F(mode + j % 5 + 1, 8))
                             for j, (u, v) in enumerate(topology))
            direct = forest_by_masks(size, weighted)
            assert direct == forest_partitions(size, weighted)
            counts["exact_forests"] += len(direct)
            probs = configuration_probabilities(size, 72, direct)
            assert sum(value * falling(72, len(pattern))
                       for pattern, value in probs.items()) == 1
            for partition in partitions(size):
                result = evaluate(probs, dict(mobius_coefficients(partition)))
                assert result == direct.get(partition, 0) / 72 ** len(partition)
                counts["mobius_inversion_identities"] += 1
            quartets = {}
            top_quartets = topology_quartets(size, topology)
            for leaves in combinations(range(size), 4):
                reduced = defaultdict(F)
                for forest, weight in direct.items():
                    reduced[project(forest, leaves)] += weight
                probs4 = configuration_probabilities(4, 72, reduced)
                scores = {}
                for shape in quartet_pairings(leaves):
                    local_pairing = tuple(sorted(sum(1 << leaves.index(i) for i in pair)
                                                 for pair in shape))
                    scores[shape] = evaluate(probs4, dict(mobius_coefficients(local_pairing)))
                    expected = reduced[local_pairing] / 72 ** 2
                    assert scores[shape] == expected >= 0
                    counts["quartet_contrasts"] += 1
                if size == 6:
                    four_state_probs = configuration_probabilities(4, 4, reduced)
                    for shape, score in scores.items():
                        pattern = tuple(sorted(sum(1 << leaves.index(i) for i in pair)
                                               for pair in shape))
                        projected_score = evaluate(four_state_probs, dict(mobius_coefficients(pattern)))
                        assert projected_score * 4 ** 2 == score * 72 ** 2
                        counts["four_state_quartet_contrasts"] += 1
                nonzero = [shape for shape, score in scores.items() if score > 0]
                assert nonzero == [top_quartets[leaves]]
                quartets[leaves] = nonzero[0]
            rebuilt = reconstruct_quartets(size, quartets)
            assert topology_quartets(size, rebuilt) == top_quartets
            counts["reconstructed_trees"] += 1
    bad_table = topology_quartets(5, FIVE)
    quartet = next(iter(bad_table))
    bad_table[quartet] = next(s for s in quartet_pairings(quartet) if s != bad_table[quartet])
    try:
        reconstruct_quartets(5, bad_table)
    except ValueError:
        counts["incompatible_tables_rejected"] += 1
    else:
        raise AssertionError("incompatible quartet table was accepted")
    return counts


def assert_genome_slots():
    base = (1, -2, 3, 4)
    reverse = tuple(-gene for gene in reversed(base))
    rotated = base[1:] + base[:1]
    slots = successor_slots((base, reverse, rotated, base))
    assert len(slots) == 8 and all(len(set(slot)) == 1 for slot in slots)
    scores = quartet_scores(slots, 4, 6)
    assert all(score == 0 for quartet in scores.values() for score in quartet.values())
    assert successor_slots((base,))[:2] == ((-2,), (-4,))
    return Counter(signed_successor_slots=len(slots))


if __name__ == "__main__":
    results = assert_printed() + assert_decompositions() + assert_genome_slots()
    print(json.dumps(dict(sorted(results.items())), indent=2))
