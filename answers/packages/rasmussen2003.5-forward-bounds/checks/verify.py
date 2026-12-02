"""Exact rational tests of the prefix certificates and personal-best updates."""

from collections import Counter
from fractions import Fraction as Q
from math import prod
from random import Random


class Model:
    def __init__(self, initial, next_state, emissions, finish):
        self.initial = initial
        self.next_state = next_state
        self.emissions = emissions
        self.finish = finish

    def step(self, masses, letter):
        return [
            self.emissions[v][letter] * sum(
                a * row[v] for a, row in zip(masses, self.next_state)
            )
            for v in range(len(masses))
        ]

    def likelihood(self, word):
        masses = self.initial
        for letter in word:
            masses = self.step(masses, letter)
        return sum(a * b for a, b in zip(masses, self.finish))


def exhaustive(model, words):
    return prod(model.likelihood(word) for word in words)


def trie_statistics(words):
    letters = Counter()
    prefixes = Counter()
    terminals = Counter(words)
    for word in words:
        letters.update(word)
        prefixes.update(word[:i] for i in range(1, len(word) + 1))
    return letters, prefixes, terminals


def assess(model, stats, incumbent, visit_bound=lambda bound: None):
    letters, prefixes, terminals = stats
    mu = {a: max(row[a] for row in model.emissions) for a in letters}
    bound = prod(mu[a] ** count for a, count in letters.items())
    visit_bound(bound)
    if bound < incumbent:
        return None, 0
    if bound == 0:
        return 0, 0

    # Increasing prefix length visits every edge after its parent.
    # The verifier keeps the visited vectors to test arbitrary depth cutoffs.
    vectors = {(): model.initial}
    steps = 0
    for prefix in [(), *sorted(prefixes, key=lambda p: (len(p), p))]:
        if prefix:
            a = prefix[-1]
            parent = vectors[prefix[:-1]]
            vector = model.step(parent, a)
            steps += 1
            if sum(vector) == 0:
                visit_bound(0)
                return (None if incumbent > 0 else 0), steps
            bound *= (sum(vector) / (mu[a] * sum(parent))) ** prefixes[prefix]
            visit_bound(bound)
            if bound < incumbent:
                return None, steps
            vectors[prefix] = vector

        if prefix in terminals:
            vector = vectors[prefix]
            exact = sum(a * b for a, b in zip(vector, model.finish))
            bound *= (exact / sum(vector)) ** terminals[prefix]
            visit_bound(bound)
            if bound < incumbent:
                return None, steps
            if bound == 0:
                return 0, steps

    return bound, steps


def random_candidate(rng):
    dimension = rng.randrange(1, 5)
    next_state = []
    finish = []
    emissions = []
    for _ in range(dimension):
        weight = [rng.randrange(5) for _ in range(dimension + 2)]
        weight[-1] += 1
        next_state.append([Q(w, sum(weight)) for w in weight[:dimension]])
        finish.append(Q(weight[-2], sum(weight)))
        a = Q(rng.randrange(9), 8)
        emissions.append([a, 1 - a])
    initial = [rng.randrange(1, 6) for _ in range(dimension)]
    return Model([Q(w, sum(initial)) for w in initial], next_state, emissions, finish)


def chain(length, emit):
    # State zero is begin; state length is the last emitting state.
    return Model(
        [Q(int(v == 0)) for v in range(length + 1)],
        [[Q(int(v == u + 1)) for v in range(length + 1)] for u in range(length + 1)],
        [[emit, 1 - emit] for _ in range(length + 1)],
        [Q(int(v == length)) for v in range(length + 1)],
    )


def main():
    rng = Random(1336)
    decision_count = 0
    for _ in range(100):
        words = [
            tuple(rng.randrange(2) for _ in range(rng.randrange(6)))
            for _ in range(rng.randrange(1, 8))
        ]
        stats = trie_statistics(words)
        models = [random_candidate(rng) for _ in range(12)]
        scores = [exhaustive(model, words) for model in models]
        baselines = [0, *scores, 1]
        for model, score in zip(models, scores):
            for incumbent in baselines:
                bounds = []
                result, _ = assess(model, stats, incumbent, bounds.append)
                assert all(score <= b for b in bounds)
                assert all(a >= b for a, b in zip(bounds, bounds[1:]))
                assert result == (None if score < incumbent else score)
                decision_count += 1

        # Feed retained exact bests into subsequent decisions in four personal streams.
        best = list(enumerate(scores[:4]))
        certified = best.copy()
        for idx, (model, score) in enumerate(zip(models[4:], scores[4:]), 4):
            particle = idx % 4
            if score > best[particle][1]:
                best[particle] = idx, score
            old_score = certified[particle][1]
            result, _ = assess(model, stats, old_score)
            if result is not None and result > old_score:
                certified[particle] = idx, result
            assert certified == best
            assert max(certified, key=lambda x: (x[1], -x[0])) == max(
                best, key=lambda x: (x[1], -x[0])
            )

    for length in range(1, 12):
        words = [(0,) * length]
        stats = trie_statistics(words)
        incumbent = exhaustive(chain(length, Q(3, 4)), words)
        assert incumbent == Q(3, 4) ** length
        for cap in (Q(0), Q(1, 8), Q(1, 4)):
            assert assess(chain(length, cap), stats, incumbent) == (None, 0)
        # Maximum emission on an unreachable state, so composition alone ties.
        losing = chain(length, Q(1, 4))
        losing.emissions[0] = [Q(3, 4), Q(1, 4)]
        assert assess(losing, stats, incumbent) == (None, 1)
    print(f"{decision_count} exact score decisions and 44 early-stop witnesses passed")


if __name__ == "__main__":
    main()
