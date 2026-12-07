"""Check source-level correction using quartet signatures from path distances."""

from collections import deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from decoder import decode, disagreements, refutations


@lru_cache
def rooted(labels):
    if len(labels) == 1:
        return labels
    return tuple(
        (left, right)
        for size in range(1, len(labels))
        for other in combinations(labels[1:], size - 1)
        for left in rooted((labels[0], *other))
        for right in rooted(tuple(x for x in labels if x != labels[0] and x not in other))
    )


def as_graph(shape):
    graph = {}
    next_internal = -1

    def visit(branch):
        nonlocal next_internal
        if isinstance(branch, int):
            graph[branch] = set()
            return branch
        vertex = next_internal
        next_internal -= 1
        graph[vertex] = set()
        for child in branch:
            adjacent = visit(child)
            graph[vertex].add(adjacent)
            graph[adjacent].add(vertex)
        return vertex

    if isinstance(shape, tuple) and len(shape) < 3:
        return {leaf: set(shape) - {leaf} for leaf in shape}
    visit(shape)
    return graph


def quartet_word(graph, labels):
    distances = {}
    for leaf in labels:
        row = {leaf: 0}
        queue = deque([leaf])
        while queue:
            vertex = queue.popleft()
            for neighbor in graph[vertex]:
                if neighbor not in row:
                    row[neighbor] = row[vertex] + 1
                    queue.append(neighbor)
        distances[leaf] = row
    signature = []
    for a, b, c, d in combinations(labels, 4):
        scores = (
            distances[a][b] + distances[c][d],
            distances[a][c] + distances[b][d],
            distances[a][d] + distances[b][c],
        )
        rank = min(range(3), key=scores.__getitem__)
        assert scores.count(scores[rank]) == 1
        signature.append(rank)
    return tuple(signature)


@lru_cache
def topologies(labels):
    if len(labels) <= 3:
        shapes = (labels,)
    else:
        shapes = (
            (labels[0], *shape)
            for shape in rooted(labels[1:])
        )
    return {
        quartet_word(graph, labels): graph
        for shape in shapes
        for graph in (as_graph(shape),)
    }


def validate_refutations(taxa, sources):
    expected = {pair: set() for pair in combinations(taxa, 2)}
    for index, source in enumerate(sources):
        scope = tuple(x for x in taxa if x in source)
        for quartet, rank in zip(combinations(scope, 4), quartet_word(source, scope), strict=True):
            a, b, c, d = quartet
            cherries = (
                {(a, b), (c, d)}, {(a, c), (b, d)}, {(a, d), (b, c)}
            )[rank]
            for pair in set(combinations(quartet, 2)) - cherries:
                expected[pair].add(index)
    assert refutations(taxa, sources, track_indices=True) == expected
    assert refutations(taxa, sources, track_indices=False) == {
        pair: len(indices) for pair, indices in expected.items()
    }


def check():
    rng = Random(1671)
    taxa = (0, 2, 6, 9, 11, 17)
    trees = topologies(taxa)
    assert len(trees) == 105
    quartet_scopes = list(combinations(taxa, 4))
    mixed = [taxa[:-1], taxa[1:], (0, 9, 17), (2, 6), (11,), ()]
    scopes = quartet_scopes * 2 + mixed
    count = 0
    for truth_word, truth in trees.items():
        exact = [quartet_word(truth, scope) for scope in scopes]
        observations = [topologies(scope)[word] for scope, word in zip(scopes, exact, strict=True)]
        erased, *wrong = rng.sample(range(len(quartet_scopes) * 2 + 2), 3)
        for index in wrong:
            alternatives = topologies(scopes[index])
            signature = rng.choice([word for word in alternatives if word != exact[index]])
            observations[index] = alternatives[signature]
        preserved = [{v: neighbors.copy() for v, neighbors in graph.items()} for graph in observations]
        validate_refutations(taxa, observations)
        inferred = decode(taxa, observations, erasures={erased})
        assert quartet_word(inferred, taxa) == truth_word
        assert disagreements(inferred, observations, erasures={erased}) == set(wrong)
        assert observations == preserved
        family = lambda errors: errors <= set(wrong)
        assert quartet_word(
            decode(taxa, observations, admissible=family, erasures={erased}), taxa
        ) == truth_word
        count += 1
    return {
        "mixed_profiles_with_two_replacements_and_one_erasure": count,
        "refutation_oracle": "unique minimum of the three quartet distance sums",
        "both_decoder_rules_and_input_preservation": True,
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
