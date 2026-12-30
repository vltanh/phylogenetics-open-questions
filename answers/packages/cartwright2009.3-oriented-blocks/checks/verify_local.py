"""Recover the shortest shared prefix and private tails from exact word probabilities."""

from dataclasses import replace
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import prod

from model import Model, forward
from verify import events


def cycle_word(u, v, model):
    total = Q(0)
    for i, j, a, b, weight in events(model):
        if i + a != len(u) or j + b != len(v):
            continue
        private = prod(model.letter[x] for x in u[i:] + v[j:])
        if i and j:
            ancestral = prod(model.shared_letter[x, y] for x, y in zip(u[:i], v[:j], strict=True))
        else:
            ancestral = prod(model.letter[x] for x in u[:i] + v[:j])
        total += weight * private * ancestral
    return total


def deconvolve(law, q):
    @cache
    def kernel(u, v):
        rest = law(u, v) - (1 - q if not u and not v else 0)
        for i, j in product(range(len(u) + 1), range(len(v) + 1)):
            if i or j:
                rest -= q * law(u[:i], v[:j]) * kernel(u[i:], v[j:])
        return rest / (q * law("", ""))
    return kernel


def check(model):
    @cache
    def law(u, v):
        return forward(u, v, model)

    kernel = deconvolve(law, model.continuation)
    alphabet = tuple(model.letter)
    words = ["".join(x) for i in range(3) for x in product(alphabet, repeat=i)]
    for u, v in product(words, repeat=2):
        assert kernel(u, v) == cycle_word(u, v, model)
    m = next(k for k, d in enumerate(model.deletion_mass, 1) if d)
    x, y = alphabet
    tail = x * (m - 1)
    marg = {z: kernel(z + tail, "") for z in alphabet}
    pi = {z: w / sum(marg.values()) for z, w in marg.items()}
    assert pi == model.letter

    def contrast(a="", b=""):
        return (kernel(x + tail + a, x + tail + b) * pi[y]
                - kernel(y + tail + a, x + tail + b) * pi[x])

    assert contrast()
    for i in range(2):
        ratios = []
        for k in range(1, len(model.insertion_mass) + 2):
            suffix = x * k
            marker = contrast(suffix, "") if i == 0 else contrast("", suffix)
            ratios.append(marker / (contrast() * pi[x] ** k))
        odds = sum(ratios)
        assert odds / (1 + odds) == model.insertion[i]
        assert tuple(r / odds for r in ratios) == model.insertion_mass + (0,)
    independent = {(u, v): pi[u] * pi[v] for u, v in product(pi, repeat=2)}
    null = replace(model, shared_letter=independent)
    assert (cycle_word(x + tail, x + tail, null) * pi[y]
            == cycle_word(y + tail, x + tail, null) * pi[x])


def main():
    pi = {"a": Q(1, 3), "b": Q(2, 3)}
    shared = {(x, y): (pi[x] * pi[y] + int(x == y) * pi[x]) / 2
              for x, y in product(pi, repeat=2)}
    for deletion, insertion in [
        ((1,), (1,)),
        ((0, 1), (0, 1)),
        ((Q(2, 5), Q(3, 5)), (Q(2, 5), Q(3, 5))),
        ((0, Q(1, 2), Q(1, 2)), (Q(4, 5), Q(1, 5))),
    ]:
        check(Model(Q(1, 3), (Q(3, 4),) * 2, (Q(2, 5),) * 2, deletion, insertion, pi, shared))
    print("PASS exact deconvolution, unilateral frequencies, dependent and independent contrasts")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
