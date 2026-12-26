"""Compare exact word-series coefficients with independent event-generator powers."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import comb

EMPTY = ()


def ode_taylor(target, initial, q, deaths, birth, composition, degree):
    """Evaluate the finite suffix/prefix convolution system in the paper."""
    alphabet = range(len(q))
    marks = (None, *range(len(initial)))
    substrings = {target[i:j] for i in range(len(target) + 1)
                  for j in range(i, len(target) + 1)}
    entries = [(a, mark) for a in alphabet for mark in marks]
    root = {word: [F(word == EMPTY)] for word in substrings}
    fam = {entry: {word: [F(word == (entry,))] for word in substrings}
           for entry in entries}

    def coefficient_convolution(left, right, word, k):
        return sum(left[word[:i]][j] * right[word[i:]][k - j]
                   for i in range(len(word) + 1) for j in range(k + 1))

    for k in range(degree):
        mixture = {word: [sum(composition[a] * fam[a, None][word][j]
                              for a in alphabet) for j in range(k + 1)]
                   for word in substrings}
        next_root = {}
        next_fam = {}
        for word in substrings:
            next_root[word] = birth * (coefficient_convolution(root, mixture, word, k)
                                       - root[word][k]) / (k + 1)
            for a, mark in entries:
                values = fam[a, mark]
                substitution = sum(q[a][b] * fam[b, mark][word][k] for b in alphabet)
                death = deaths[a] * (int(word == EMPTY and k == 0) - values[word][k])
                insertion = birth * (coefficient_convolution(values, mixture, word, k)
                                     - values[word][k])
                next_fam[a, mark, word] = (substitution + death + insertion) / (k + 1)
        for word in substrings:
            root[word].append(next_root[word])
            for a, mark in entries:
                fam[a, mark][word].append(next_fam[a, mark, word])

    generating = root
    for mark, a in enumerate(initial):
        component = fam[a, mark]
        generating = {word: [coefficient_convolution(generating, component, word, k)
                             for k in range(degree + 1)] for word in substrings}
    return generating[target]


def events(word, q, deaths, birth, composition):
    """Independent forward construction directly on tagged finite words."""
    for i, (a, mark) in enumerate(word):
        yield word[:i] + word[i + 1:], deaths[a]
        for b, rate in enumerate(q[a]):
            if b != a:
                yield word[:i] + ((b, mark),) + word[i + 1:], rate
    for i in range(len(word) + 1):
        for b, probability in enumerate(composition):
            yield word[:i] + ((b, None),) + word[i:], birth * probability


def generator_taylor(initial, q, deaths, birth, composition, degree):
    state = tuple((a, i) for i, a in enumerate(initial))
    terms = [{state: F(1)}]
    for k in range(1, degree + 1):
        following = defaultdict(F)
        for word, coefficient in terms[-1].items():
            if coefficient:
                for child, rate in events(word, q, deaths, birth, composition):
                    if rate:
                        value = coefficient * rate / k
                        following[child] += value
                        following[word] -= value
        terms.append(following)
    for k, term in enumerate(terms):
        assert sum(term.values()) == int(k == 0)
    return terms


def multiply(first, second):
    return [[sum(first[i][k] * second[k][j] for k in range(len(first)))
             for j in range(len(first))] for i in range(len(first))]


def verify():
    degree = 4
    tests = 0
    scenarios = [
        (((-2, 2), (1, -1)), (F(1, 3), F(4, 3)), F(3, 2), (F(4, 5), F(1, 5))),
        (((-1, 1), (0, 0)), (0, F(3, 2)), F(1, 3), (F(1), F(0))),
        (((0, 0), (3, -3)), (0, 0), F(5, 2), (F(0), F(1))),
        (((-2, 2), (1, -1)), (F(1, 3), 0), F(0), (F(2, 3), F(1, 3))),
        (((-2, 2, 0), (0, -3, 3), (4, 0, -4)),
         (F(1, 3), F(2, 3), F(5, 3)), F(3, 2), (F(1, 4), F(1, 4), F(1, 2))),
    ]
    for q, deaths, birth, composition in scenarios:
        for initial in (EMPTY, (0,), (1, 0)):
            forward = generator_taylor(initial, q, deaths, birth, composition, degree)
            targets = {word for term in forward for word in term if len(word) <= 3}
            targets.update(tuple((a, None) for a in word)
                           for n in range(3) for word in product(range(len(q)), repeat=n))
            for word in targets:
                predicted = ode_taylor(word, initial, q, deaths, birth, composition, degree)
                expected = [term.get(word, F(0)) for term in forward]
                assert predicted == expected, (word, predicted, expected)
                tests += 1
            for a, death in enumerate(deaths):
                original = [list(qrow) + [deaths[i]] for i, qrow in enumerate(q)]
                for i, value in enumerate(deaths):
                    original[i][i] -= value
                original.append([birth * x for x in composition] + [-birth])
                square = multiply(original, original)
                endpoint_second = square[a][-1] - 4 * birth * death
                sequence_second = 2 * generator_taylor((a,), q, deaths, birth, composition, 2)[2][EMPTY]
                assert endpoint_second - sequence_second == -2 * birth * death
    a = F(1, 4)
    assert (1 - a) ** 2 / (1 - a ** 2 * (1 - a)) == F(36, 61)
    assert F(36, 61) - F(5, 8) == -F(17, 488)
    # Independent exact tree-bound check for pure birth with e^(-lambda*t)=1/2.
    # Sum two root letters plus the immortal link and cap at size ten.
    tail = 1 - sum(F(comb(k - 1, 2), 2 ** k) for k in range(3, 12))
    assert F(0) < tail < F(3 * 2, 12)
    return {"degree": degree, "tagged_target_comparisons": tests,
            "rate_models": len(scenarios), "one_letter_composition_minus_direct": "-17/488",
            "pure_birth_tail": str(tail)}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
