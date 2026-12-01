"""Compare against signed successor scores without using the solver's matchings."""
from itertools import combinations_with_replacement, permutations, product
from random import Random
from median import solve


def genomes(n):
    return [tuple(a * b for a, b in zip(p, signs)) for p in permutations(range(1, n + 1))
            for signs in product((-1, 1), repeat=n)]


def signatures(order):
    # Retain distinguished ends. An internal adjacency also occurs reversed and negated.
    inside = [min((a, b), (-b, -a)) for a, b in zip(order, order[1:])]
    return {("start", order[0]), ("end", order[-1]), *inside}


def verify(profile, options):
    sig = [signatures(o) for o in profile]
    def objective(word):
        candidate = signatures(word)
        return sum(len(s - candidate) for s in sig)
    optimum = min(objective(word) for word in options)
    answer = solve(profile, optimum)
    assert answer is not None and optimum == answer[0] == objective(answer[1])
    if optimum:
        assert solve(profile, optimum - 1) is None
    return optimum


rng = Random(549)
count = 0
for n in (1, 2, 3):
    words = genomes(n)
    for k in (1, 2, 3, 4):
        if n == 3 and k >= 3:
            profiles = [rng.choices(words, k=k) for _ in range(100)]
        else:
            profiles = combinations_with_replacement(words, k)
        for profile in profiles:
            verify(profile, words)
            count += 1

# Bias frequencies towards a backbone, and include strict-threshold ties.
words = genomes(4)
for _ in range(100):
    mixture = rng.choices(words, k=4)
    profile = rng.choices(mixture, k=rng.randrange(5, 20))
    verify(profile, words)
    count += 1

for n in range(7, 19):
    ring = tuple(range(1, n + 1))
    rotations = [ring[i:] + ring[:i] for i in range(n)]
    # Each ring edge has weight n-1. At most n-1 of these edges can be used,
    # and all other edges have weight at most one. Each rotation attains this.
    budget = 3 * (n - 1)
    cost, witness = solve(rotations, budget)
    assert cost == budget and set(witness) == set(ring)
    assert sum(len(signatures(s) - signatures(witness)) for s in rotations) == budget
    assert solve(rotations, budget - 1) is None

assert solve([()], 0) == (0, ())
print(f"{count} independently optimized profiles; 12 high-frequency cycle families; empty gene set")
