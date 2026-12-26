"""Cross-check the collapsed window sampler on an exact rational TKF91 tree."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod
from random import Random

from sampler import CollapsedSampler, locked_classes, support
from tkf91 import Branch, TKF91


def one_state_likelihood(tree, words):
    """The unconstrained one-state recursion of Lunter et al. (2003), Theorem 1."""
    n = len(words)

    @cache
    def factor(node, prefix, mask):
        spec = tree.branches[node]
        if node in tree.leaf_rows:
            row = tree.leaf_rows[node]
            if (mask >> row) & 1:
                observed = words[row][prefix[row] - 1]
                return tuple(F(a == observed) for a in tree.alphabet), -spec.birth * tree.stationary[observed]
            return tuple(F(0) for _ in tree.alphabet), F(1)
        gap = F(1)
        alive = [F(1)] * len(tree.alphabet)
        for child in tree.children[node]:
            child_spec = tree.branches[child]
            child_alive, child_gap = factor(child, prefix, mask)
            gap *= child_gap
            for a in tree.alphabet:
                alive[a] *= child_spec.extinct * child_gap + sum(
                    (child_spec.homologous * child_spec.substitution[a][b]
                     + child_spec.new * tree.stationary[b]) * child_alive[b]
                    for b in tree.alphabet
                )
        return tuple(alive), gap - spec.birth * sum(p * x for p, x in zip(tree.stationary, alive))

    zero = (0,) * n
    denominator = factor(tree.root, zero, 0)[1]

    @cache
    def likelihood(prefix):
        if prefix == zero:
            return prod(branch.immortal_stop for branch in tree.branches) / denominator
        total = F(0)
        for mask in range(1, 1 << n):
            old = tuple(p - ((mask >> i) & 1) for i, p in enumerate(prefix))
            if min(old) >= 0:
                total -= factor(tree.root, prefix, mask)[1] * likelihood(old)
        return total / denominator

    return likelihood(tuple(map(len, words)))


def deterministic_demo():
    # TKF91 with birth 1, death 2, branch time log(2), and symmetric
    # two-state substitution rate 1/2. All factors are rational here.
    alphabet = (F(1, 2), F(1, 2))
    substitution = ((F(3, 4), F(1, 4)), (F(1, 4), F(3, 4)))
    branch = Branch(F(1, 3), F(2, 3), F(1, 6), F(1, 18), substitution)
    root = Branch(F(1, 2), F(1), F(0), F(0), substitution)
    tree = TKF91(((), (), (), (0, 1), (3, 2)), 4, (branch,) * 4 + (root,), alphabet)
    words = ((0, 1), (1,), (0,))
    stops, arcs = tree.compile()
    assert any(not arc.batch for arc in arcs)
    assert any(len(arc.batch) > 1 for arc in arcs)
    for arc in arcs:
        mask = support(arc.batch)
        emitted = [i for i in range(len(words)) if (mask >> i) & 1]
        total = F(0)
        for letters in product(tree.alphabet, repeat=len(emitted)):
            column = [[0] for _ in words]
            for row, letter in zip(emitted, letters):
                column[row][0] = letter
            total += arc.emission(column, (0,) * len(words))
        assert total == 1

    sampler = CollapsedSampler(stops, arcs, row_count=len(tree.leaves))
    unconditional = sampler.condition(words)
    masses = unconditional.all_masses()
    assert len(masses) > 5 and sum(masses.values()) == unconditional.mass
    assert unconditional.mass == one_state_likelihood(tree, words)
    assert sampler.condition(iter(words)).mass == unconditional.mass
    for incomplete in (words[1:], (*words, ())):
        try:
            sampler.condition(incomplete)
        except ValueError:
            pass
        else:
            raise AssertionError("a mismatched observed row count was accepted")
    try:
        sampler.condition(words, ({(0, len(words[0]))},))
    except ValueError:
        pass
    else:
        raise AssertionError("a locked label beyond the observed row was accepted")

    # Compare each conditioned dynamic program to filtering the complete
    # unconstrained law. Validate reversibility on the resulting fibers.
    rng = Random(1903)
    windows = (((0, 2), (0, 1), (0, 1)), ((1, 2), (0, 1), (0, 1)),
               ((0, 2), (0, 0), (0, 1)), ((0, 1), (0, 1), (0, 0)))
    for window in windows:
        fiber_cache = {}
        for current, current_mass in masses.items():
            locks = locked_classes(current, window)
            expected = {h: q for h, q in masses.items() if locked_classes(h, window) == locks}
            if locks not in fiber_cache:
                fiber_cache[locks] = sampler.condition(words, locks)
            filtered = fiber_cache[locks]
            forward_mass = filtered.all_masses()
            assert forward_mass == expected
            assert filtered.mass == sum(expected.values())
            for target, target_mass in expected.items():
                reverse = fiber_cache[locked_classes(target, window)]
                assert current_mass * forward_mass[target] / filtered.mass == (
                    target_mass * reverse.all_masses()[current] / reverse.mass)
            assert sampler.gibbs(words, current, window, rng) in expected

    # Check local-window connectivity of this exact support without full refresh.
    local_windows = tuple(product(*(((0, 0),) + tuple((i, i + 1) for i in range(len(word)))
                                    for word in words)))
    reached = {next(iter(masses))}
    agenda = list(reached)
    for current in agenda:
        for window in local_windows:
            locks = locked_classes(current, window)
            for other in masses:
                if other not in reached and locked_classes(other, window) == locks:
                    reached.add(other)
                    agenda.append(other)
    assert reached == set(masses)

    print(f"Verified {len(stops)} states and {len(arcs)} arcs on a rational TKF91 instance.")
    print(f"Exact data likelihood {unconditional.mass}, {len(masses)} supported leaf homologies.")
    print("All tested Gibbs fibers agree with unconditional filtering and the source one-state total.")


if __name__ == "__main__":
    deterministic_demo()
