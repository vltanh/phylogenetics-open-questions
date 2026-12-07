"""Audit finite flux, null visible inversions and certified toy likelihoods."""

from dataclasses import replace
from decimal import Decimal, localcontext
from itertools import product

from words import (
    Q, ToyModel, endpoint_bounds, finite_rows, local_rates, make_word,
    probability_bounds, symbols,
)


def fixture():
    return ToyModel(
        letter_mass=(Q(2, 3), Q(1, 3)), flip=(1, 0), length_decay=Q(1, 3),
        deletion=Q(1, 2), deletion_decay=Q(1, 2),
        inversion=Q(1, 4), inversion_decay=Q(1, 3), substitution=Q(3, 5),
    )


def test_flux(model):
    states = [make_word(letters) for n in range(4) for letters in product(range(2), repeat=n)]
    rows = {s: local_rates(model, s, 3) for s in states}
    for s in states:
        assert rows[s][1] == (len(s) + 1) * model.insertion_tail(3 - len(s))
        for t in states:
            assert model.mass(s) * rows[s][0].get(t, 0) == model.mass(t) * rows[t][0].get(s, 0)
    zeros = make_word((0, 0))
    larger = make_word((0, 0, 0))
    assert rows[zeros][0][larger] == 3 * model.inserted(1) * model.letter_mass[0]
    assert rows[larger][0][zeros] == 3 * model.deleted(1)
    assert rows[()][0][larger] == model.inserted(3) * model.letter_mass[0] ** 3
    unequal = make_word((0, 1, 0))
    # The context change is visible on only one endpoint, so symmetric evaluation matters.
    changed = make_word((0, 0, 0))
    assert (rows[unequal][0][changed] - model.inversion) == (
        model.substitution * model.letter_mass[0] * 2 * 2
    )


def test_marks(model):
    inversion_only = replace(model, deletion=Q(0), substitution=Q(0))
    state = make_word((0, 1), marked=True)
    common = replace(inversion_only, inversion_decay=Q(1, 3))
    word_same = ((0, -2), (1, -1))
    edges, _ = local_rates(common, state, 2)
    assert symbols(word_same) == symbols(state) and word_same != state
    assert edges[word_same] == common.inversion * common.inversion_decay
    plain = make_word((0, 1))
    plain_edges, _ = local_rates(common, plain, 2)
    assert plain not in plain_edges
    marked_rows = finite_rows(common, state, 2)
    plain_rows = finite_rows(common, plain, 2)
    for source, (marked_edges, loss) in marked_rows.items():
        ordinary = make_word(symbols(source))
        word_edges, word_loss = plain_rows[ordinary]
        assert word_loss == loss
        for visible, rate in word_edges.items():
            assert rate == sum(q for target, q in marked_edges.items()
                               if symbols(visible) == symbols(target))
    lo, hi = probability_bounds(marked_rows, state, lambda x: x == word_same, Q(1, 4), 12)
    assert 0 < lo <= hi < 1


def exp_fraction(x):
    # An independent high-precision value for comparison with the rational enclosure.
    with localcontext() as ctx:
        ctx.prec = 70
        return Q((Decimal(x.numerator) / Decimal(x.denominator)).exp())


def test_likelihood(model):
    only_substitution = replace(model, deletion=Q(0), inversion=Q(0))
    initial = make_word((0,))
    time = Q(4, 5)
    event = lambda state: state == initial
    rows = finite_rows(only_substitution, initial, 1)
    exact = model.letter_mass[0] + model.letter_mass[1] * exp_fraction(
        -only_substitution.substitution * time
    )
    first = probability_bounds(rows, initial, event, time, 5)
    second = probability_bounds(rows, initial, event, time, 15)
    assert first[0] <= second[0] <= exact <= second[1] <= first[1]
    assert second[1] - second[0] < Q(1, 10**12)
    assert endpoint_bounds(only_substitution, initial, event, 0, 1, 0) == (
        model.mass(initial), model.mass(initial)
    )

    # With only the empty word retained the killed semigroup is one-dimensional.
    rows = finite_rows(model, (), 0)
    within = exp_fraction(-model.insertion_tail(0) * time)
    lo, hi = probability_bounds(rows, (), lambda _state: True, time, 15)
    assert lo <= within <= hi and hi == 1 and within - lo < Q(1, 10**12)
    # A larger length cap can only reveal additional retained trajectories.
    lower = [
        endpoint_bounds(model, (), lambda x: x == (), time, cutoff, 20)[0]
        for cutoff in range(4)
    ]
    assert all(a < b for a, b in zip(lower, lower[1:]))


def main():
    model = fixture()
    test_flux(model)
    test_marks(model)
    test_likelihood(model)
    print("Exact rational flux, marked projections and likelihood enclosures passed.")


if __name__ == "__main__":
    main()
