"""Exact support cases and a separated-match Markov fixture on synthetic symbols."""

from fractions import Fraction

from local_pair_priors import Model, UNSET, log_odds_inputs, posterior, recover_local_labels


def verify_support():
    background = {0: Fraction(1, 2), 1: Fraction(1, 2)}
    diagonal = {(a, b): background[a] if a == b else 0
                for a in background for b in background}
    independent = {(a, b): background[a] * background[b]
                   for a in background for b in background}
    matrix = {(1, 1): {UNSET: (1,), 0: (1,)}}
    factor, odds = log_odds_inputs((0,), (1,), background, background, [diagonal])
    assert odds == {(1, 1): (0,)}
    try:
        posterior(1, 1, (0, 1), [Model(factor, odds, matrix)])
    except ValueError as error:
        assert str(error) == "observations have zero prior predictive probability"
    else:
        raise AssertionError("a posterior requires positive evidence")

    factor, odds = log_odds_inputs((0,), (1,), background, background, [independent])
    assert odds == {(1, 1): (1,)}
    assert posterior(1, 1, (1,), [Model(factor, odds, matrix)]) == (
        Fraction(1, 4), [(1,)], [{}]
    )
    assert recover_local_labels({}, odds, {(1, 1): (1,)}) == {}


def verify_markov_gap():
    # Only the two diagonal corner matches have positive odds. The block prior
    # selects two blocks, so their labels must be joined across the two gap moves.
    positions = [(i, j) for i in range(1, 4) for j in range(1, 4)]
    odds = {cell: (0, 0) for cell in positions}
    odds[1, 1] = (Fraction(1, 2), Fraction(3, 2))
    odds[3, 3] = (Fraction(1, 3), Fraction(5, 3))
    initial = (Fraction(2, 3), Fraction(1, 3))
    kernel = ((Fraction(1, 4), Fraction(3, 4)), (Fraction(4, 5), Fraction(1, 5)))
    transitions = {cell: {UNSET: initial, 0: kernel[0], 1: kernel[1]} for cell in positions}
    masses = {
        (a, b): initial[a] * odds[1, 1][a] * kernel[a][b] * odds[3, 3][b]
        for a in range(2) for b in range(2)
    }
    total = sum(masses.values())
    evidence, blocks, matches = posterior(3, 3, (0, 0, 1), [Model(1, odds, transitions)])
    # Nine choices of two rows and two columns, with four diagonal runs among
    # them. The unique three-match alignment has a single block.
    assert evidence == total / 5
    assert blocks == [(0, 0, 1)]
    assert matches == [{
        **{(1, 1, a): sum(masses[a, b] for b in range(2)) / total for a in range(2)},
        **{(3, 3, b): sum(masses[a, b] for a in range(2)) / total for b in range(2)},
    }]


if __name__ == "__main__":
    verify_support()
    verify_markov_gap()
    print("Zero support and separated Markov match calculations passed.")
