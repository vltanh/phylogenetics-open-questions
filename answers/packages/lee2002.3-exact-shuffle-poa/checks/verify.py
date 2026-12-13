"""Independent enumeration and regression checks for the shuffle POA draft."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import factorial
from random import Random

from shuffle_poa import Model, completions, tail_interval


def all_paths(pred):
    ending = []
    for v, parents in enumerate(pred):
        paths = [(v,)]
        for u in parents:
            paths.extend(path + (v,) for path in ending[u])
        ending.append(paths)
    return [path for paths in ending for path in paths]


def global_score(model, word, path):
    """Enumerate all moves as an independent fixed-path global alignment."""
    @cache
    def finish(i, j, last):
        if i == len(word) and j == len(path):
            return 0
        options = []
        if i < len(word) and j < len(path):
            options.append(model.scores[path[j]][word[i]] + finish(i + 1, j + 1, "M"))
        if i < len(word):
            cost = model.extension_i if last == "I" else model.opening_i
            options.append(finish(i + 1, j, "I") - cost)
        if j < len(path):
            cost = model.extension_d if last == "D" else model.opening_d
            options.append(finish(i, j + 1, "D") - cost)
        return max(options)

    return finish(0, 0, "")


def reference_score(model, word):
    scores = (
        global_score(model, word[i:j], path)
        for path in all_paths(model.pred)
        for i in range(len(word))
        for j in range(i + 1, len(word) + 1)
    )
    return max(0, max(scores, default=0))


def literal_model(labels, pred, alphabet_size):
    scores = tuple(
        tuple(1 if a == label else -3 for a in range(alphabet_size))
        for label in labels
    )
    return Model(tuple(pred), scores, 3, 3, 3, 3)


def recombination_example():
    poa = literal_model((0, 2, 1, 2, 0), ((), (), (0, 1), (2,), (2,)), 3)
    named_paths = literal_model((0, 1, 2, 2, 1, 0), ((), (0,), (1,), (), (3,), (4,)), 3)
    words = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    assert [poa.local_score(word) for word in words] == [3, 2, 2]
    assert [named_paths.local_score(word) for word in words] == [2, 2, 2]
    assert tail_interval(poa, (2, 1, 0), 3) == (1, 1)
    assert tail_interval(named_paths, (2, 1, 0), 3) == (0, 0)


def random_models():
    random = Random(74193)
    score_checks = 0
    count_checks = 0
    interval_checks = 0
    rank_checks = 0
    for trial in range(90):
        nodes = random.randrange(0, 6)
        alphabet = random.randrange(1, 4)
        pred = tuple(
            tuple(u for u in range(v) if random.choice((False, True)))
            for v in range(nodes)
        )
        scores = tuple(
            tuple(random.randrange(-4, 4) for _ in range(alphabet))
            for _ in range(nodes)
        )
        model = Model(pred, scores, *(random.randrange(4) for _ in range(4)))
        query = tuple(random.randrange(alphabet) for _ in range(trial % 6))
        counts = tuple(query.count(letter) for letter in range(alphabet))
        words = set(permutations(query))
        assert len(words) == completions(counts)
        histogram = Counter()
        for word in words:
            result = reference_score(model, word)
            assert model.local_score(word) == result, (model, word, result)
            histogram[result] += 1
            score_checks += 1

        total = len(words)
        ranks = []
        for score, multiplicity in histogram.items():
            hits, _ = tail_interval(model, counts, score)
            ranks.extend([Fraction(hits, total)] * multiplicity)
        for numerator in range(total):
            level = Fraction(numerator, total)
            assert Fraction(sum(rank <= level for rank in ranks), total) <= level
            rank_checks += 1

        for t in range(max(histogram) + 2):
            exact = sum(count for score, count in histogram.items() if score >= t)
            assert tail_interval(model, counts, t, prune=False) == (exact, exact)
            assert tail_interval(model, counts, t) == (exact, exact)
            count_checks += 1
            lower, upper = 0, completions(counts)
            for layers in range(len(query) + 1):
                low, high = tail_interval(model, counts, t, max_layers=layers)
                assert lower <= low <= exact <= high <= upper
                lower, upper = low, high
                interval_checks += 1

    print(f"{score_checks} independent local scores")
    print(f"{count_checks} exact tails, with and without the cutoff")
    print(f"{interval_checks} nested cutoff intervals")
    print(f"{rank_checks} finite upper-rank retention levels")


def hardness_cases():
    random = Random(53083)
    cases = 0
    for size in range(2, 6):
        ordered_pairs = [(u, v) for u in range(size) for v in range(size) if u != v]
        masks = (
            product((False, True), repeat=len(ordered_pairs))
            if size < 4
            else (tuple(bool(random.getrandbits(1)) for _ in ordered_pairs) for _ in range(20))
        )
        for mask in masks:
            edges = {edge for edge, present in zip(ordered_pairs, mask) if present}
            labels = list(range(size))
            pred = [()] * size
            for u, v in sorted(set(ordered_pairs) - edges):
                pred.extend(((), (len(labels),)))
                labels.extend((u, v))
            forbidden_graph = literal_model(labels, pred, size)
            paths = sum(
                all(pair in edges for pair in zip(word, word[1:]))
                for word in permutations(range(size))
            )
            assert tail_interval(forbidden_graph, (1,) * size, 2) == (
                factorial(size) - paths,
                factorial(size) - paths,
            )
            for word in permutations(range(size)):
                assert (forbidden_graph.local_score(word) < 2) == all(
                    pair in edges for pair in zip(word, word[1:])
                )
            cases += 1
    print(f"{cases} Hamiltonian-path count identities")


if __name__ == "__main__":
    recombination_example()
    random_models()
    hardness_cases()
