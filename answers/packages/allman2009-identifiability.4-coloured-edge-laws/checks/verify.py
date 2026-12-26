"""Check model recovery and the original clique coarsening by exact arithmetic."""

from itertools import combinations, product
from math import comb, prod
from random import Random

from sympy import Matrix, Rational as Q, diag

from recover import decode, evaluation_matrix, same_parameters, words_of_length


def additive_model(priors, signatures):
    size = len(priors)
    laws = []
    for c in range(len(signatures[0])):
        mean = sum(priors[a] * signature[c] for a, signature in enumerate(signatures))
        laws.append(Matrix(size, size,
                           lambda a, b: signatures[a][c] + signatures[b][c] - mean))
    assert all(prob > 0 for law in laws for prob in law)
    return laws


def moments(priors, laws, depth):
    signatures = list(zip(*(matrix * priors for matrix in laws), strict=True))
    words = words_of_length(len(laws), depth)
    values = evaluation_matrix(words, signatures)
    design = values * diag(*priors)
    return (words, values * priors, design * values.T,
            [design * diag(*(law * priors)) * values.T for law in laws],
            [design * law * design.T for law in laws])


def labelled_event(priors, laws, vertices, edges):
    """Direct latent-assignment summation for individual observable events."""
    return sum(prod(priors[a] for a in groups) *
               prod(laws[c][groups[i], groups[j]] for i, j, c in edges)
               for groups in product(range(len(priors)), repeat=vertices))


def crosscheck_events(priors, laws, depth, data):
    words, first, gram, extra, bridge = data
    tests = 0
    for a, b in product(range(len(words)), repeat=2):
        left = [(0, i + 2, c) for i, c in enumerate(words[a])]
        right = [(1, depth + i + 2, c) for i, c in enumerate(words[b])]
        second_spoke_set = [(0, depth + i + 2, c) for i, c in enumerate(words[b])]
        assert first[a] == labelled_event(priors, laws, depth + 2, left)
        assert gram[a, b] == labelled_event(priors, laws, 2 * depth + 2, left + second_spoke_set)
        tests += 2
        for c in range(len(laws)):
            assert extra[c][a, b] == labelled_event(
                priors, laws, 2 * depth + 2, left + second_spoke_set + [(0, 1, c)])
            assert bridge[c][a, b] == labelled_event(
                priors, laws, 2 * depth + 2, left + right + [(0, 1, c)])
            tests += 2
    return tests


def verify_models():
    random = Random(320125)
    examples = []
    signatures = [(Q(1, 2), Q(1, 4), Q(1, 4)), (Q(1, 4), Q(1, 2), Q(1, 4)),
                  (Q(1, 4), Q(1, 4), Q(1, 2))]
    assert all(len(set(column)) < 3 for column in zip(*signatures, strict=True))
    priors = Matrix([Q(1, 3)] * 3)
    examples.append((priors, additive_model(priors, signatures), 1))
    for classes, colors in ((2, 3), (3, 2), (4, 3), (4, 5), (6, 3), (7, 6)):
        depth = next(d for d in range(1, classes) if comb(d + colors - 1, colors - 1) >= classes)
        for replicate in range(2):
            masses = [1 if replicate == 0 else random.randint(1, 5) for _ in range(classes)]
            priors = Matrix([Q(mass, sum(masses)) for mass in masses])
            # Symmetric, nonadditive edge laws with rational coordinates.
            laws = [Matrix.zeros(classes) for _ in range(colors)]
            for a in range(classes):
                for b in range(a, classes):
                    entries = [random.randint(2, 15) for _ in range(colors)]
                    for law, weight in zip(laws, entries, strict=True):
                        law[a, b] = law[b, a] = Q(weight, sum(entries))
            examples.append((priors, laws, depth))
    events = 0
    for priors, laws, depth in examples:
        data = moments(priors, laws, depth)
        assert same_parameters(priors, laws, decode(*data, classes=len(priors)))
        if len(priors) <= 3:
            events += crosscheck_events(priors, laws, depth, data)
    return len(examples), events


def check_coarsening():
    vertices = 4
    edges = list(combinations(range(vertices), 2))
    states = list(product(range(2), repeat=vertices))
    single = Matrix([[Q(1, 5), Q(2, 5)], [Q(2, 5), Q(4, 5)]])
    binary = {}
    colored = {}
    for groups in states:
        terms = [(1 - single[groups[a], groups[b]], single[groups[a], groups[b]])
                 for a, b in edges]
        binary[groups] = {pattern: prod(term[c] for term, c in zip(terms, pattern, strict=True))
                          for pattern in product(range(2), repeat=len(edges))}
        colored[groups] = dict.fromkeys(binary[groups], Q(0))
        for pattern in product(range(3), repeat=len(edges)):
            coarsened = tuple(int(c == 2) for c in pattern)
            factor = prod(term[1] if c == 2 else term[0] / 2
                          for term, c in zip(terms, pattern, strict=True))
            colored[groups][coarsened] += factor
    assert binary == colored
    assert Matrix([list(row.values()) for row in binary.values()]).rank() == len(states)
    return len(states) * len(next(iter(binary.values())))


if __name__ == "__main__":
    models, events = verify_models()
    print(f"Recovered {models} models, checked {events} direct event probabilities "
          f"and {check_coarsening()} coarsened clique entries.")
