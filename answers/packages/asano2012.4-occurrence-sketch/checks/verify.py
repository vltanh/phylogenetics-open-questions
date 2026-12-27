"""Verify hardwired cluster multiplicities and shared sign sketches."""

from collections import Counter, defaultdict
from fractions import Fraction
from graphlib import TopologicalSorter
from itertools import combinations, product
from random import Random


def cluster_profile(children, leaf_labels, leaf_bits):
    descendants = {}
    for node in TopologicalSorter(children).static_order():
        if node in leaf_labels:
            descendants[node] = leaf_bits[leaf_labels[node]]
        else:
            mask = 0
            for child in children[node]:
                mask |= descendants[child]
            descendants[node] = mask
    return Counter(descendants.values())


def brute_profile(children, leaf_labels, leaf_bits):
    clusters = Counter()
    for node in children:
        pending = [node]
        seen = set()
        while pending:
            vertex = pending.pop()
            if vertex not in seen:
                seen.add(vertex)
                pending.extend(children[vertex])
        clusters[sum(leaf_bits[leaf_labels[v]] for v in seen if v in leaf_labels)] += 1
    return clusters


def coordinates(profile):
    return {(cluster, j) for cluster, count in profile.items() for j in range(count)}


def sketches(profiles, width, random):
    owners = defaultdict(list)
    for index, profile in enumerate(profiles):
        for coordinate in coordinates(profile):
            owners[coordinate].append(index)
    output = [[0] * width for _ in profiles]
    signs = {}
    for coordinate, indices in sorted(owners.items()):
        vector = tuple(random.choice((-1, 1)) for _ in range(width))
        signs[coordinate] = vector
        for index in indices:
            for j, entry in enumerate(vector):
                output[index][j] += entry
    return output, signs


def verify():
    leaves = {"a": (), "b": (), "c": ()}
    labels = {key: key for key in leaves}
    bits = {label: 1 << index for index, label in enumerate(labels)}
    overlapping = {**leaves, "r": ("x", "y"), "x": ("a", "h"),
                   "y": ("b", "h"), "h": ("c",)}
    transitive = {**overlapping, "r": ("x", "y", "c")}
    tree = {**leaves, "r": ("a", "x"), "x": ("b", "c")}
    profiles = []
    for network in (overlapping, transitive, tree):
        result = cluster_profile(network, labels, bits)
        assert result == brute_profile(network, labels, bits)
        profiles.append(result)
    assert profiles[0][bits["c"]] == 2
    assert profiles[0] == profiles[1]

    for counts in product(range(4), repeat=2):
        profiles.append(Counter({1: counts[0], 2: counts[1]}))
    for left, right in combinations(profiles, 2):
        distance = sum(abs(left[key] - right[key]) for key in left.keys() | right.keys())
        assert distance == len(coordinates(left) ^ coordinates(right))

    width = 11
    output, signs = sketches(profiles, width, Random(760))
    assert output[0] == output[1]
    for profile, sketch in zip(profiles, output):
        assert sketch == [sum(signs[c][j] for c in coordinates(profile)) for j in range(width)]

    # Independent signs have mean zero and squared mean one per occurrence.
    first = coordinates(Counter({1: 2, 2: 1}))
    second = coordinates(Counter({1: 1, 2: 2}))
    union = sorted(first | second)
    differences = [int(c in first) - int(c in second) for c in union]
    projection_squares = [
        sum(a * b for a, b in zip(differences, signs)) ** 2
        for signs in product((-1, 1), repeat=len(union))
    ]
    assert Fraction(sum(projection_squares), len(projection_squares)) == len(first ^ second)
    print("Hardwired profiles, multiplicity distances and shared sign sketches agree.")


if __name__ == "__main__":
    verify()
