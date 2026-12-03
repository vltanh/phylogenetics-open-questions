"""Continuous-time variant with a Poisson immigration phase at each edge."""
from decimal import Decimal
from itertools import product
from math import prod

from model import emission_calculator, positive_block, survival_patterns


def forward_poisson(model, sequences, means):
    """Evaluate with Decimal edge counts and other Decimal model probabilities."""
    children = model.children()
    nodes = len(children)
    leaves = tuple(i for i in range(nodes) if not children[i])
    if len(leaves) != len(sequences):
        raise ValueError("supply one sequence per leaf in node order")
    leaf_index = {leaf: i for i, leaf in enumerate(leaves)}
    patterns = survival_patterns(model)
    column = emission_calculator(model)
    support = [
        [
            (tuple(sorted(leaf_index[i] for i in mask)), probability)
            for mask, probability in weights.items() if mask and probability
        ]
        for weights in patterns
    ]
    zero = [patterns[0].get(frozenset(), 0)]
    zero.extend(
        (-means[i] * (1 - patterns[i].get(frozenset(), 0))).exp()
        for i in range(1, nodes)
    )
    after = [prod(zero[i + 1:]) for i in range(nodes)]
    q = model.continuation
    closure = 1 - q * prod(zero)
    sizes = tuple(map(len, sequences))
    tables = [dict() for _ in range(nodes + 1)]
    # Run of nonempty blocks within a particular origin phase.
    runs = [[dict() for _ in range(sum(sizes) + 1)] for _ in range(nodes)]

    def update(origin, index, source):
        masses = model.ancestral_length if origin == 0 else model.inserted_length
        return positive_block(origin, index, source, support[origin], masses, sequences, leaves, column)

    for index in product(*(range(n + 1) for n in sizes)):
        additional = [update(0, index, tables[0])]
        for origin in range(1, nodes):
            value = 0
            coefficient = Decimal(1)
            for count in range(1, sum(index) + 1):
                previous = tables[origin] if count == 1 else runs[origin][count - 1]
                current = update(origin, index, previous)
                runs[origin][count][index] = current
                coefficient *= means[origin] / count
                value += coefficient * current
            additional.append(zero[origin] * value)

        tables[0][index] = (int(not any(index)) + q * sum(w * v for w, v in zip(after, additional))) / closure
        for h, (stay, step) in enumerate(zip(zero, additional)):
            tables[h + 1][index] = stay * tables[h][index] + step
    return (1 - q) * tables[0][sizes]
