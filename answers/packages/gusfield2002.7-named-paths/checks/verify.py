"""Exact finite replay of the named-endpoint graph-realization reduction."""
import argparse
from heapq import heapify, heappop, heappush
from itertools import combinations, permutations, product
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import NamedTemporaryFile

from named_paths import Instance, decode, path_ends, read_ohto


def labelled_tree(n, code):
    if n == 1:
        return ()
    degree = [1] * n
    for v in code:
        degree[v] += 1
    leaves = [i for i in range(n) if degree[i] == 1]
    heapify(leaves)
    edges = []
    for v in code:
        u = heappop(leaves)
        edges.append((u, v))
        degree[v] -= 1
        if degree[v] == 1:
            heappush(leaves, v)
    return tuple(edges + [tuple(leaves)])


def all_trees(n):
    if n == 1:
        yield ()
    else:
        for code in product(range(n), repeat=n-2):
            yield labelled_tree(n, code)


def tree_paths(edges):
    neighbors = [[] for _ in range(len(edges) + 1)]
    for i, (a, b) in enumerate(edges):
        neighbors[a].append((i, b))
        neighbors[b].append((i, a))
    all_pairs = {}
    for start in range(len(neighbors)):
        stack = [(start, None, frozenset())]
        while stack:
            v, previous, labels = stack.pop()
            all_pairs[start, v] = labels
            stack.extend((u, v, labels | {i}) for i, u in neighbors[v] if u != previous)
    return all_pairs


def brute(instance):
    for shape in all_trees(instance.event_count + 1):
        for edges in permutations(shape):
            paths = tree_paths(edges)
            for loc in product(range(instance.event_count + 1), repeat=instance.sample_count):
                if all(paths[loc[a], loc[b]] == events for a, b, events in instance.observations):
                    return True
    return False


def check_exchange():
    comparisons, true_count = 0, 0
    for n in range(3, 7):
        for edges in all_trees(n):
            all_paths = tree_paths(edges)
            ends_by_labels = {labels: (a, b) for (a, b), labels in all_paths.items() if a < b}
            for e, f in combinations(range(len(edges)), 2):
                common = set(edges[e]) & set(edges[f])
                if not common:
                    continue
                v = next(iter(common))
                rest = [j for j in range(len(edges)) if j not in (e, f)]
                for k in range(1, len(rest) + 1):
                    for selection in combinations(rest, k):
                        labels = frozenset(selection)
                        c1 = ends_by_labels.get(labels | {e})
                        c2 = ends_by_labels.get(labels | {f})
                        comparisons += 1
                        if c1 and c2:
                            true_count += 1
                            assert v in ends_by_labels[labels]
                            assert set(c1) & set(edges[e]) == set(edges[e]) - {v}
                            assert set(c2) & set(edges[f]) == set(edges[f]) - {v}
    return comparisons, true_count


def check_certs():
    rng = Random(731)
    n_trials = 500
    empty = 0
    for _ in range(n_trials):
        n, m = rng.randrange(1, 10), rng.randrange(13)
        edges = labelled_tree(m + 1, [rng.randrange(m+1) for _ in range(max(0, m-1))])
        loc = tuple(rng.randrange(m+1) for _ in range(n))
        paths = tree_paths(edges)
        observations = tuple((a, b, paths[loc[a], loc[b]]) for a, b in combinations(range(n), 2)
                             if rng.randrange(3))
        empty += sum(not labels for _, _, labels in observations)
        inst = Instance(m, n, observations)
        augment = list(edges)
        for i, v in enumerate(loc):
            augment.extend(((v, m + 1 + 2*i), (v, m + 2 + 2*i)))
        answer = decode(inst, augment)
        paths_after = tree_paths(answer.edges)
        for a, b, labs in observations:
            assert paths_after[answer.locations[a], answer.locations[b]] == labs
    return n_trials, empty


def difficult_fixtures():
    # Ordinary parity fails on the cycle when all three pairs use one event.
    i = Instance(1, 3, ((0, 1, {0}), (1, 2, {0}), (0, 2, {0})))
    # Parity holds here, but the two event splits of the four named states cross.
    states = (set(), {0}, {1}, {0, 1})
    j = Instance(2, 4, tuple((a, b, states[a] ^ states[b])
                             for a, b in combinations(range(4), 2)))
    assert not brute(i) and not brute(j)
    assert path_ends(((0, 1), (2, 3), (3, 4), (4, 2))) is None
    # Two separate measured components and an unused event row.
    k = Instance(3, 4, ((0, 1, {0}), (2, 3, {1})))
    return (i, j, k)


def check_backend(java, classes, scratch, fixtures):
    scratch.mkdir(parents=True, exist_ok=True)
    scratch = scratch.resolve()
    rng = Random(38786)
    cases = list(fixtures)
    measured_pairs = tuple(combinations(range(3), 2))
    choices = (None, set(), {0}, {1}, {0, 1})
    for row in product(choices, repeat=len(measured_pairs)):
        obs = tuple((a, b, labels) for (a, b), labels in zip(measured_pairs, row)
                    if labels is not None)
        cases.append(Instance(2, 3, obs))
    for _ in range(45):
        n, m = rng.randrange(1, 5), rng.randrange(4)
        obs = tuple((a, b, {j for j in range(m) if rng.randrange(2)})
                    for a, b in combinations(range(n), 2) if rng.randrange(3))
        cases.append(Instance(m, n, obs))

    plausible = 0
    for inst in cases:
        with NamedTemporaryFile(mode="w", dir=scratch, encoding="ascii") as source:
            source.write(inst.ohto_input())
            source.flush()
            result = subprocess.run([java, "-cp", classes, "GRP", source.name], cwd=scratch,
                                    check=True, capture_output=True, text=True)
        cert = read_ohto(inst, result.stdout)
        assert (cert is not None) == brute(inst), (inst, result.stdout)
        if cert:
            plausible += 1
            paths = tree_paths(cert.edges)
            assert all(paths[cert.locations[a], cert.locations[b]] == obs
                       for a, b, obs in inst.observations)
    return {"cases": len(cases), "exhaustive_two_event_three_sample_cases": 125,
            "accepted_and_independently_verified": plausible}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--java")
    parser.add_argument("--ohto-classes")
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    compared, accepted = check_exchange()
    certificates, empty = check_certs()
    fixtures = difficult_fixtures()
    results = {
        "two_marker_exhaustive_configurations": compared,
        "two_marker_satisfied_premise": accepted,
        "known_phylogeny_roundtrips": certificates,
        "empty_observations_on_collocated_samples": empty,
        "explicit_named_no_instances": 2,
    }
    if args.java or args.ohto_classes or args.scratch:
        if not (args.java and args.ohto_classes and args.scratch):
            parser.error("--java, --ohto-classes and --scratch must be supplied together")
        results["optional_ohto_backend"] = check_backend(
            args.java, args.ohto_classes, args.scratch, fixtures)
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
