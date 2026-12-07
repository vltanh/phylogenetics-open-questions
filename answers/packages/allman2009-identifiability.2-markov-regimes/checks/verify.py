"""Verify exact finite-sample reconstruction and nongeneric obstructions."""

from itertools import permutations
from math import comb
from random import Random

from sympy import Matrix, Rational, diag, ones

from recover import advance, observed_blocks, recover, words


def normalized(weights):
    total = sum(weights)
    return tuple(Rational(x, total) for x in weights)


def random_model(regimes, alphabet, memory, seed, symmetric=False, stationary=False):
    random = Random(seed)
    contexts = words(alphabet, memory)
    if symmetric:
        transition = Rational(3, 5) * Matrix.eye(regimes) + Rational(2, 5 * regimes) * ones(regimes)
    else:
        transition = Matrix([normalized([random.randrange(1, 22) for _ in range(regimes)])
                             for _ in range(regimes)])
    emissions = {}
    for h in contexts:
        across = [normalized([random.randrange(1, 30) for _ in range(alphabet)])
                  for _ in range(regimes)]
        for y in range(alphabet):
            emissions[h, y] = tuple(row[y] for row in across)
    if stationary:
        initial = stationary_law(transition, emissions, contexts, alphabet)
    else:
        weights = normalized([random.randrange(1, 20) for _ in range(len(contexts) * regimes)])
        initial = {h: Matrix([weights[i * regimes:(i + 1) * regimes]])
                   for i, h in enumerate(contexts)}
    return transition, emissions, initial


def stationary_law(transition, emissions, contexts, alphabet):
    regimes = transition.rows
    states = [(h, i) for h in contexts for i in range(regimes)]
    index = {state: pos for pos, state in enumerate(states)}
    kernel = Matrix.zeros(len(states))
    for source, (h, i) in enumerate(states):
        for y in range(alphabet):
            for j in range(regimes):
                target = index[advance(h, y), j]
                kernel[source, target] = transition[i, j] * emissions[h, y][j]
    eigenbasis = (kernel.T - Matrix.eye(len(states))).nullspace()
    assert len(eigenbasis) == 1
    probabilities = eigenbasis[0] / sum(eigenbasis[0])
    assert all(x > 0 for x in probabilities)
    return {h: Matrix([[probabilities[index[h, i]] for i in range(regimes)]]) for h in contexts}


def data(model, alphabet, memory, count):
    transition, emissions, initial = model
    edge = {index: transition * diag(*values) for index, values in emissions.items()}
    state = initial
    for _ in range(count - memory):
        extended = {}
        for word, row in state.items():
            h = word[-memory:]
            for y in range(alphabet):
                extended[word + (y,)] = row * edge[h, y]
        state = extended
    law = {word: sum(row) for word, row in state.items()}
    assert sum(law.values()) == 1
    return law


def match(model, recovered):
    transition, emissions, initial = model
    estimate, observed_emissions, observed_initial = recovered
    return any(
        estimate == transition.extract(p, p)
        and all(observed_emissions[key] == tuple(values[i] for i in p)
                for key, values in emissions.items())
        and all(observed_initial[h] == row[:, p] for h, row in initial.items())
        for p in permutations(range(transition.rows))
    )


def block_width(regimes, alphabet):
    width = 0
    while comb(width + alphabet - 1, alphabet - 1) < regimes:
        width += 1
    return width


def check_identifiable():
    cases = [
        (1, 2, 2, 41, True, False),
        (2, 2, 1, 42, False, False),
        (3, 2, 1, 43, True, False),
        (2, 2, 3, 44, True, False),
        (3, 3, 2, 45, False, True),
        (4, 2, 2, 46, False, False),
        (4, 3, 1, 47, False, False),
    ]
    for regimes, alphabet, memory, seed, symmetric, stationary in cases:
        model = random_model(regimes, alphabet, memory, seed, symmetric, stationary)
        width = block_width(regimes, alphabet)
        count = memory + 2 * width + 1
        law = data(model, alphabet, memory, count)
        assert match(model, recover(law, regimes, alphabet, memory, width))
        _, _, observed, _ = observed_blocks(law, alphabet, memory, width)
        assert all(matrix.rank() == regimes for matrix in observed.values())
        print(f"Exact recovery: r={regimes}, d={alphabet}, m={memory}, length={count}")
    transition, emissions, first_state = random_model(3, 2, 3, 48)
    shift = transition ** 2
    current_state = {h: row * shift for h, row in first_state.items()}
    model = (transition, emissions, current_state)
    law = data(model, 2, 3, 8)
    A, B, ending = recover(law, 3, 2, 3, 2)
    starting = {h: row * (A ** 2).inv() for h, row in ending.items()}
    assert match((transition, emissions, first_state), (A, B, starting))
    print("Exact recovery in the source's first-hidden-state convention")
    return len(cases) + 1


def obstruction(memory, singular, second):
    contexts = words(2, memory)
    half = Rational(1, 2)
    third = Rational(1, 3)
    if singular:
        weights = (third, 1 - third) if second else (half, half)
        transition = Matrix([weights, weights])
    else:
        persistence = Rational(3, 5) if second else Rational(4, 5)
        transition = Matrix([[persistence, 1 - persistence], [1 - persistence, persistence]])
    emissions = {}
    for h in contexts:
        q = Rational(1 + h[0], 3)
        if singular:
            one = (q - (Rational(1, 6) if second else Rational(1, 12)), q + Rational(1, 12))
        else:
            one = (q, q)
        emissions[h, 1] = one
        emissions[h, 0] = tuple(1 - x for x in one)
    initial = {h: Matrix([[half / len(contexts), half / len(contexts)]]) for h in contexts}
    return transition, emissions, initial


def check_obstructions():
    for memory in (1, 2, 3):
        for singular in (False, True):
            left, right = (obstruction(memory, singular, second) for second in (False, True))
            assert not match(left, right)
            assert data(left, 2, memory, memory + 5) == data(right, 2, memory, memory + 5)
    return 6


if __name__ == "__main__":
    examples = check_identifiable()
    pairs = check_obstructions()
    print(f"{examples} exact reconstructions and {pairs} pairs of observationally equivalent models")
