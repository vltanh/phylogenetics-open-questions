"""Literal hidden-path sums and rectangle choice on synthetic finite models."""

from itertools import product

from sympy import Matrix, Rational as Q

from recover import recover
from verify import data, match, random_model


def literal_law(model, alphabet, memory, length):
    transition, emissions, initial = model
    regimes = transition.rows
    result = {}
    for word in product(range(alphabet), repeat=length):
        first = word[:memory]
        probability = 0
        for path in product(range(regimes), repeat=length - memory + 1):
            weight = initial[first][path[0]]
            for t in range(memory, length):
                index = t - memory
                context = word[index:t]
                old, new = path[index:index + 2]
                weight *= transition[old, new] * emissions[context, word[t]][new]
            probability += weight
        result[word] = probability
    return result


def repeated_source_rows():
    transition = Matrix([[Q(2, 3), Q(1, 3)], [Q(1, 4), Q(3, 4)]])
    common = ((Q(1, 2), Q(1, 3), Q(1, 6)), (Q(1, 6), Q(1, 3), Q(1, 2)))
    other = ((Q(1, 3), Q(1, 3), Q(1, 3)), (Q(1, 7), Q(2, 7), Q(4, 7)))
    rows = (common, common, other)
    emissions = {((h,), y): tuple(rows[h][i][y] for i in (0, 1))
                 for h, y in product(range(3), repeat=2)}
    initial = {(0,): Matrix([[Q(1, 11), Q(2, 11)]]),
               (1,): Matrix([[Q(3, 11), Q(1, 11)]]),
               (2,): Matrix([[Q(2, 11), Q(2, 11)]])}
    return transition, emissions, initial


def check():
    for model, alphabet, memory, width in (
        (repeated_source_rows(), 3, 1, 1),
        (random_model(2, 2, 2, 72, stationary=True), 2, 2, 1),
        (random_model(1, 3, 2, 73), 3, 2, 0),
    ):
        n = memory + 2 * width + 1
        law = literal_law(model, alphabet, memory, n)
        assert law == data(model, alphabet, memory, n)
        estimate = recover(law, model[0].rows, alphabet, memory, width)
        assert match(model, estimate)
        assert literal_law(estimate, alphabet, memory, n + 1) == literal_law(model, alphabet, memory, n + 1)
    special = repeated_source_rows()
    assert all(special[1][(0,), y] == special[1][(1,), y] for y in range(3))
    valid = literal_law(special, 3, 1, 4)
    invalid = dict(valid)
    key = next(iter(invalid))
    invalid[key] += 1
    for bad in (invalid, {k: value for k, value in valid.items() if k != key}):
        try:
            recover(bad, 2, 3, 1, 1)
        except ValueError:
            continue
        raise AssertionError("invalid observation law accepted")
    print("Literal hidden paths, an alternate separating rectangle, and invalid laws checked exactly.")


if __name__ == "__main__":
    check()
