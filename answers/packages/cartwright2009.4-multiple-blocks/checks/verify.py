"""Check exact likelihoods, existence of the inverse, and two tree regimes."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from inverse import extract_ancestral
from model import Model, forward, survival_patterns


def make_model(times, ancestral, inserted):
    f = Fraction
    letter = {x: f(1, 2) for x in 'AC'}
    substitution = {(x, y): f(3 if x == y else 1, 4) for x, y in product(letter, repeat=2)}
    return Model((-1, 0, 0, 1, 1), tuple(f(3, 4)**t for t in times),
                 (f(1), *(1 - f(2, 3)**t for t in times[1:])), f(2, 5), ancestral, inserted,
                 letter, ({},) + (substitution,) * 4)


def brute_patterns(model, origin, marks):
    children = model.children()
    nodes = len(children)
    leaves = [i for i in range(nodes) if not children[i]]
    result = defaultdict(Fraction)
    for flags in product((0, 1), repeat=nodes - 1):
        present = {origin}
        weight = 1
        for i, survives in enumerate(flags, 1):
            weight *= model.survival[i] if survives else 1 - model.survival[i]
            if model.parent[i] in present and i != origin:
                if survives:
                    present.add(i)
                else:
                    weight *= marks[i]
        result[frozenset(i for i in leaves if i in present)] += weight
    return result


def cycle_enumerator(model, deletion_marks, insertion_marks):
    nodes = len(model.parent)
    children = model.children()
    leaves = [i for i in range(nodes) if not children[i]]
    patterns = [brute_patterns(model, n, deletion_marks) for n in range(nodes)]

    @cache
    def letter_mass(origin, observations):
        descendants = {origin}
        for node in range(origin + 1, nodes):
            if model.parent[node] in descendants:
                descendants.add(node)
        descendants = sorted(descendants)
        result = 0
        for letters in product(model.letters, repeat=len(descendants)):
            state = dict(zip(descendants, letters))
            if all(state[i] == letter for i, letter in observations):
                weight = model.letters[state[origin]]
                weight *= prod(
                    model.substitution[i][state[model.parent[i]], state[i]]
                    for i in descendants if i != origin
                )
                result += weight
        return result

    @cache
    def phase(origin, words):
        if origin == nodes:
            return int(not any(words))
        probability = model.insertion[origin]
        marked_birth = probability * insertion_marks[origin]
        if origin == 0:
            masses = model.ancestral_length
        else:
            masses = model.inserted_length
        result = (1 - probability + marked_birth * patterns[origin][frozenset()]) * phase(origin+1, words)
        for length, mass in enumerate(masses, 1):
            for mask, weight in patterns[origin].items():
                if mask and all(len(word) >= length for leaf, word in zip(leaves, words) if leaf in mask):
                    emitted = prod(
                        letter_mass(origin, tuple((leaf, word[i]) for leaf, word in zip(leaves, words)
                                                  if leaf in mask))
                        for i in range(length)
                    )
                    remaining = tuple(word[length:] if leaf in mask else word for leaf, word in zip(leaves, words))
                    result += marked_birth * weight * mass * emitted * phase(origin+1, remaining)
        return result

    empty = ('',) * len(leaves)
    q = model.continuation

    @cache
    def likelihood(words):
        value = int(not any(words)) * (1 - q)
        for indices in product(*(range(len(word) + 1) for word in words)):
            if any(indices):
                prefix = tuple(word[:i] for word, i in zip(words, indices))
                suffix = tuple(word[i:] for word, i in zip(words, indices))
                value += q * phase(0, prefix) * likelihood(suffix)
        return value / (1 - q * phase(0, empty))

    return likelihood


def length_kernel(model, leaves):
    result = {(0,) * len(leaves): 1}
    for origin, patterns in enumerate(survival_patterns(model)):
        weights = defaultdict(Fraction)
        birth = model.insertion[origin]
        weights[(0,) * len(leaves)] += 1 - birth
        masses = model.ancestral_length if origin == 0 else model.inserted_length
        for mask, probability in patterns.items():
            for k, m in enumerate(masses, 1):
                weights[tuple(k if i in mask else 0 for i in leaves)] += birth * probability * m
        output = defaultdict(Fraction)
        for (prev, a), (extra, b) in product(result.items(), weights.items()):
            output[tuple(i + j for i, j in zip(prev, extra))] += a * b
        result = output
    assert sum(result.values()) == 1
    return result


def pgf(masses, z):
    return sum(d * z**k for k, d in enumerate(masses, 1))


def verify_identification(model, times):
    f = Fraction
    kernel = length_kernel(model, (2, 3))
    p, p_deep, deletion = extract_ancestral(kernel)
    assert p == f(3, 4)
    assert p_deep == p ** (times[1] + times[3])

    # Leaf 2 is attached directly to the root with unit branch length.
    # Its all-silent insertion factor identifies exp(-lambda) exactly.
    first_zero = sum(w for (i, _), w in kernel.items() if i == 0)
    insertion_base = first_zero / (1 - p)
    assert insertion_base == f(2, 3)
    for z in (f(1, 7), f(1, 2), f(4, 5)):
        d = deletion(z)
        assert d == pgf(model.ancestral_length, z)
        first = sum(w * z**i for (i, _), w in kernel.items())
        insertion = (first / (1 - p + p * d) - insertion_base) / (1 - insertion_base)
        assert insertion == pgf(model.inserted_length, z)
        terminal = 1 - insertion_base**times[3]
        ancestral = (1 - insertion_base**times[1]) * p**times[3]
        second = sum(w * z**j for (_, j), w in kernel.items())
        assert second / (1 - p_deep + p_deep * d) == prod(
            1 - theta + theta * insertion for theta in (ancestral, terminal)
        )


def verify_ultrametric():
    f = Fraction
    times = (0, 1, 2, 1, 1)
    model = make_model(times, (0, 0, f(1, 2), f(1, 2)), (f(1),))
    deep = length_kernel(model, (3,))
    root_loss = sum(w for (i,), w in deep.items() if i <= 2)
    assert 1 - root_loss == f(3, 4)**2
    no_insertion = deep[(0,)] / root_loss
    assert no_insertion == f(2, 3) * (1 - f(1, 3) * f(3, 4))
    for z in (f(1, 2), f(3, 4)):
        recovered_insertions = sum(w * z**i for (i,), w in deep.items() if i <= 2) / root_loss
        assert recovered_insertions == (f(2, 3) + f(1, 3)*z) * (f(3, 4) + f(1, 4)*z)


def main():
    f = Fraction
    times = (0, 1, 1, 2, 1)
    model = make_model(times, (f(2, 5), 0, f(3, 5)), (f(1, 4), f(3, 4)))
    unit = (1,) * len(times)
    marks = (1, f(1, 2), f(2, 3), f(3, 4), f(4, 5))
    cases = list(product(('', 'A', 'C'), repeat=3)) + [('AC', 'A', 'C'), ('A', 'AC', 'CA'), ('AC', 'AA', '')]
    reference = cycle_enumerator(model, unit, unit)
    reference_marked = cycle_enumerator(model, marks, marks)
    for case in cases:
        assert forward(model, case) == reference(case)
        assert forward(model, case, order=(0, 2, 1, 4, 3)) == reference(case)
        assert forward(model, case, deletion_marks=marks, insertion_marks=marks) == reference_marked(case)

    verify_identification(model, times)
    verify_ultrametric()
    print(f"Verified {3 * len(cases)} likelihood comparisons and both length-identification regimes.")


if __name__ == '__main__':
    main()
