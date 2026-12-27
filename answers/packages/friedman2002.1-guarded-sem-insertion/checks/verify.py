"""Independent finite checks for the guarded Structural EM construction."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from insertion import (
    ALPHABET,
    am_gm_bound,
    build_tree,
    columns,
    guarded_refine,
    insert,
    likelihood,
    split_options,
    step,
    transition,
)

GRID = (F(0), F(1, 4), F(1, 2), F(3, 4))
START = {(-1, 0): F(2, 3), (-1, 1): F(3, 4), (-1, 2): F(1, 2)}


def direct_site(tree, observed):
    nodes = {node for pair in tree for node in pair}
    hidden = sorted(nodes - observed.keys())
    result = F(0)
    for assignment in product(range(4), repeat=len(hidden)):
        states = observed | dict(zip(hidden, assignment, strict=True))
        score = F(1, 4)
        for (u, v), rho in tree.items():
            score *= (1 + (3 if states[u] == states[v] else -1) * rho) / 4
        result += score
    return result


def direct_likelihood(tree, alignment):
    return prod(direct_site(tree, site) for site in columns(alignment))


def exhaustive_insert(tree, data, sequence):
    expanded = data | {len(data): sequence}
    baseline = direct_likelihood(tree, data) * F(1, 4) ** len(sequence)
    trials = []
    for (u, v), rho in sorted(tree.items()):
        for left, right in split_options(rho):
            for pendant in GRID:
                node = min(min(pair) for pair in tree) - 1
                edges = {pair: value for pair, value in tree.items() if pair != (u, v)}
                edges[(node, u)] = left
                edges[(node, v)] = right
                edges[(node, len(data))] = pendant
                full_score = direct_likelihood(edges, expanded)
                if pendant == 0:
                    assert full_score == baseline
                trials.append((full_score, edges))
    # The first stationary placement wins whenever all nonstationary gains are <= 1.
    return max(trials, key=lambda trial: trial[0])


def verify():
    for q, r in product((*GRID, F(1)), repeat=2):
        for a, b in product(ALPHABET, repeat=2):
            assert sum(transition(q, a, x) * transition(r, x, b) for x in ALPHABET) == transition(q * r, a, b)

    for coefficients in product((F(-1), F(-1, 3), F(0), F(1, 2), F(3)), repeat=4):
        bound = am_gm_bound(coefficients, GRID[-1])
        for pendant in GRID:
            gain = prod(1 + pendant * coefficient for coefficient in coefficients)
            assert (1 - pendant) ** len(coefficients) <= gain <= bound

    for match_count in range(13):
        cap = F(63, 64)
        optimum = min(cap, max(F(0), F(4 * match_count - 12, 36)))

        def surrogate(rho):
            return (1 + 3 * rho) ** match_count * (1 - rho) ** (12 - match_count)

        for rho in (*GRID, cap):
            assert surrogate(optimum) >= surrogate(rho)

    rng = Random(2002)
    skipped_total = 0
    for _ in range(12):
        data = {taxon: tuple(rng.randrange(4) for _ in range(4)) for taxon in range(3)}
        tree = dict(START)
        for taxon in (3, 4):
            sequence = tuple(rng.randrange(4) for _ in range(4))
            expanded = data | {taxon: sequence}
            screened, gain, skipped = insert(tree, data, taxon, sequence, GRID)
            full, full_gain, _ = insert(tree, data, taxon, sequence, GRID, screen=False)
            direct_score, direct_tree = exhaustive_insert(tree, data, sequence)
            assert screened == full == direct_tree and gain == full_gain
            assert likelihood(screened, expanded) == direct_score
            assert gain * F(1, 4) ** len(sequence) * direct_likelihood(tree, data) == direct_score
            skipped_total += skipped
            tree, data = screened, expanded
    assert skipped_total > 0

    patterns = ((0, 0, 1, 1), (1, 1, 2, 2), (2, 2, 0, 0), (3, 3, 1, 1))
    alignment = dict(enumerate(zip(*patterns, strict=True)))
    old = {tip: alignment[tip] for tip in range(3)}
    before, attached, after, gain, _ = step(START, old, 3, alignment[3], GRID)
    assert likelihood(before, old) >= likelihood(START, old)
    assert likelihood(after, alignment) >= likelihood(attached, alignment)
    assert likelihood(attached, alignment) == gain * F(1, 4) ** len(patterns) * likelihood(before, old)
    worse = {pair: F(0) for pair in attached}
    assert likelihood(worse, alignment) < likelihood(attached, alignment)
    assert guarded_refine(attached, alignment, lambda *_: worse) == attached
    quartet = {
        (-2, -1): F(1, 16),
        (-2, 0): F(1, 16),
        (-2, 2): F(1, 16),
        (-1, 1): F(1, 4),
        (-1, 3): F(1, 16),
    }
    improved = guarded_refine(quartet, alignment)
    assert {(-2, -1), (-2, 2), (-2, 3), (-1, 0), (-1, 1)} == set(improved)
    assert direct_likelihood(improved, alignment) > direct_likelihood(quartet, alignment)
    five_tips = alignment | {4: (3, 0, 2, 1)}
    expanded_tree = build_tree(five_tips, tuple(five_tips), GRID)
    vertices = {v for pair in expanded_tree for v in pair}
    assert len(expanded_tree) == 7 and len(vertices) == 8
    assert all(sum(tip in pair for pair in expanded_tree) == 1 for tip in five_tips)
    assert direct_likelihood(expanded_tree, five_tips) == likelihood(expanded_tree, five_tips)
    print(
        f'400 JC compositions, 2,500 product bounds, 24 exhaustive placements '
        f'({skipped_total} pruned splits), 65 surrogate comparisons, accepted and rejected Structural EM moves'
    )


if __name__ == '__main__':
    verify()
