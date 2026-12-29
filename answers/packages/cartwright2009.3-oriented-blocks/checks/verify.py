"""Independent cycle enumeration and rational inversion fixtures."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from model import Model, forward
from recover import recover


def events(model):
    for survives1, survives2, inserts1, inserts2 in product((0, 1), repeat=4):
        bits = (survives1, survives2, inserts1, inserts2)
        probabilities = model.survival + model.insertion
        event = prod(p if bit else 1 - p for bit, p in zip(bits, probabilities))
        root_lengths = enumerate(model.deletion_mass, 1) if survives1 or survives2 else [(0, 1)]
        for root_len, a in root_lengths:
            first_lengths = enumerate(model.insertion_mass, 1) if inserts1 else [(0, 1)]
            for first_len, b in first_lengths:
                second_lengths = enumerate(model.insertion_mass, 1) if inserts2 else [(0, 1)]
                for second_len, c in second_lengths:
                    size1, size2 = survives1 * root_len, survives2 * root_len
                    yield size1, size2, first_len, second_len, event * a * b * c


def length_kernel(model):
    kernel = defaultdict(Fraction)
    for a, b, c, d, weight in events(model):
        kernel[a + c, b + d] += weight
    return kernel


def enumerate_cycles(first, second, model, marks=(1, 1, 1, 1)):
    @cache
    def pref(i, j):
        value = 1 - model.continuation if i == j == 0 else 0
        silent = 0
        for a, b, c, d, weight in events(model):
            weight *= prod(mark for mark, event in zip(marks, (a == 0, b == 0, c > 0, d > 0)) if event)
            if a + c == b + d == 0:
                silent += weight
            elif a + c <= i and b + d <= j:
                i0, j0 = i - a - c, j - b - d
                left, right = first[i0:i - c], second[j0:j - d]
                residues = prod(model.letter[x] for x in first[i - c:i] + second[j - d:j])
                if a and b:
                    residues *= prod(model.shared_letter[pair] for pair in zip(left, right))
                else:
                    residues *= prod(model.letter[x] for x in left + right)
                value += model.continuation * weight * residues * pref(i0, j0)
        return value / (1 - model.continuation * silent)
    return pref(len(first), len(second))


def main():
    f = Fraction
    pi = {'A': f(1, 2), 'C': f(1, 2)}
    pairs = {(a, b): f(3 if a == b else 1, 8) for a, b in product(pi, repeat=2)}
    examples = [
        Model(f(2, 5), (f(2, 3), f(4, 9)), (f(1, 5), f(9, 25)),
              (f(2, 5), 0, f(3, 5)), (f(1, 4), f(3, 4)), pi, pairs),
        Model(f(3, 8), (f(3, 5), f(9, 25)), (f(1, 3), f(5, 9)),
              (0, f(1, 3), f(2, 3)), (0, f(1, 2), f(1, 2)), pi, pairs),
    ]
    strings = [''.join(x) for size in range(4) for x in product(pi, repeat=size)]
    for model in examples:
        for x, y in product(strings, repeat=2):
            assert forward(x, y, model) == enumerate_cycles(x, y, model)

        for x, y in product(strings[:7], repeat=2):
            marks = (f(1, 2), f(1, 3), f(2, 3), f(3, 4))
            assert forward(x, y, model, marks) == enumerate_cycles(x, y, model, marks)

        m = next(i for i, mass in enumerate(model.deletion_mass, 1) if mass)
        minimal = [''.join(x) for x in product(pi, repeat=m)]
        observed = defaultdict(Fraction)
        for x, y in product(minimal, repeat=2):
            observed[x[0], y[0]] += forward(x, y, model)
        length_atom = sum(observed.values())
        p1, p2 = model.survival
        u1, u2 = model.insertion
        q = model.continuation
        silent = (1 - p1) * (1 - p2) * (1 - u1) * (1 - u2)
        shared = p1 * p2 * model.deletion_length(m) * (1 - u1) * (1 - u2)
        shared *= (1 - q) * q / (1 - q * silent) ** 2
        for a, b in pairs:
            assert observed[a, b] == shared * pairs[a, b] + (length_atom - shared) * pi[a] * pi[b]

        kernel = length_kernel(model)
        assert sum(kernel.values()) == 1
        p, u, deletion, insertion = recover(kernel)
        assert p == model.survival
        assert u == model.insertion
        for z in (f(1, 7), f(1, 2), f(4, 5)):
            assert deletion(z) == sum(w * z**i for i, w in enumerate(model.deletion_mass, 1))
            assert insertion(z) == sum(w * z**i for i, w in enumerate(model.insertion_mass, 1))
    print(f"Verified {len(examples) * len(strings)**2} likelihoods, {len(examples) * 49} marked recurrences, "
          "two minimal-letter mixtures, and two rational inverse fixtures.")


if __name__ == '__main__':
    main()
