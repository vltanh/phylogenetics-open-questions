"""Exact labeled histories and published unstructured concordance fixtures."""

from fractions import Fraction
from itertools import combinations
import math

import numpy as np
from scipy.linalg import expm

from concordance import Rates, first_inter_species_rule, monophyletic_rule, solve


def labeled_panmictic(forest, clades=(), stop_at=1):
    """Yield forest, clades and exact probability after a fixed number of mergers."""
    if len(forest) == stop_at:
        yield forest, clades, Fraction(1)
        return
    weight = Fraction(1, math.comb(len(forest), 2))
    for i, j in combinations(range(len(forest)), 2):
        parent = forest[i] | forest[j]
        children = tuple(group for k, group in enumerate(forest) if k not in (i, j))
        for end, history, probability in labeled_panmictic(
                children + (parent,), clades + (parent,), stop_at):
            yield end, history, weight * probability


def finite_panmictic(forest, time):
    """Use only the lineage-number pure death chain to draw the stopping count."""
    n = len(forest)
    rates = np.zeros((n, n))
    for k in range(2, n + 1):
        pair_count = math.comb(k, 2)
        rates[k - 1, k - 2] = pair_count
        rates[k - 1, k - 1] = -pair_count
    for remaining, weight in enumerate(expm(time * rates)[-1], start=1):
        if weight:
            for end, clades, p in labeled_panmictic(forest, stop_at=remaining):
                yield end, clades, weight * p


def published_demography_oracle(t3, t2):
    """Examine labeled clades after all mergers in the (2, 2, 2) model."""
    pairs = tuple(tuple(frozenset((2 * i + j,)) for j in range(2)) for i in range(3))
    a, b, c = (frozenset.union(*group) for group in pairs)
    required_clades = {a, b, c, a | b}
    total = 0.
    for a_forest, a_history, pa in finite_panmictic(pairs[0], t3):
        for b_forest, b_history, pb in finite_panmictic(pairs[1], t3):
            for c_forest, c_history, pc in finite_panmictic(pairs[2], t3 + t2):
                for ab_forest, ab_history, pab in finite_panmictic(a_forest + b_forest, t2):
                    for _, root_history, p in labeled_panmictic(ab_forest + c_forest):
                        clades = a_history + b_history + c_history + ab_history + root_history
                        if required_clades.issubset(clades):
                            total += pa * pb * pc * pab * p
    return total


def isolated(demes):
    return Rates(tuple((0.,) * demes for _ in range(demes)), (1.,) * demes)


def main():
    a, b, c1, c2 = tips = tuple(frozenset((i,)) for i in range(4))
    ab, c = a | b, c1 | c2
    histories = tuple(labeled_panmictic(tips))
    assert sum(probability for _, _, probability in histories) == 1
    accepted = [(history, p) for _, history, p in histories if ab in history and c in history]
    literal = sum(p for _, p in accepted)
    assert literal == Fraction(1, 9)
    assert sum(p for history, p in accepted if history[0] == ab) == Fraction(1, 18)

    mono = monophyletic_rule(((0, 1), 2), 3)
    root = isolated(1)
    _, mono_result = solve([[1, 1, 2]], mono, [], root)
    np.testing.assert_allclose(mono_result["success"], float(literal), rtol=0, atol=1e-14)

    split = ((1., 0.), (1., 0.), (0., 1.))
    oldest = ((1.,), (1.,))
    for t3, t2, table_value in ((.05, 0., .005), (.05, .05, .007), (.5, 0., .048),
                                (.5, .5, None)):
        epochs = [(t3, isolated(3), split), (t2, isolated(2), oldest)]
        _, outcome = solve(np.diag((2, 2, 2)), mono, epochs, root)
        oracle = published_demography_oracle(t3, t2)
        np.testing.assert_allclose(outcome["success"], oracle, rtol=0, atol=1e-14)
        if table_value is not None:
            assert round(oracle, 3) == table_value

    # The species-root checkpoint can precede a later demographic change.
    t = .7
    # A/B stay separate until the root checkpoint. The ensuing finite
    # ancestral epoch places them together before final panmixia.
    epochs = [(.2, isolated(3), split), (t, isolated(2), oldest)]
    plain = first_inter_species_rule()
    checkpoint, outcome = solve(np.eye(3, dtype=int), plain, epochs, root, observe_after=1)
    before_final, same_outcome = solve(np.eye(3, dtype=int), plain, epochs, root)
    assert checkpoint[(0, 1)] == 0.
    assert outcome == same_outcome
    np.testing.assert_allclose(before_final[(0, 1)], 1 - math.exp(-t), rtol=0, atol=1e-14)
    np.testing.assert_allclose(outcome[(0, 1)], 1 - (2 / 3) * math.exp(-t),
                               rtol=0, atol=1e-14)
    assert solve(np.eye(3, dtype=int), plain, epochs, root,
                 observe_after=0)[0] == dict.fromkeys(plain.outcomes, 0.)


if __name__ == "__main__":
    main()
