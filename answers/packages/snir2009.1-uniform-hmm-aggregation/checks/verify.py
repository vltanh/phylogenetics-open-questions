"""Independent partition, graph, likelihood and optimization checks."""

import json
import random
from fractions import Fraction as F
from itertools import product

from quotient import (
    certify,
    compile_labels,
    event_maps,
    likelihood,
    row_matrix,
    solve,
    validate_weights,
)


def partitions(n):
    """Restricted-growth strings enumerate each labelled set partition once."""

    def rec(a, maximum):
        if len(a) == n:
            yield tuple(a)
        else:
            for c in range(maximum + 2):
                yield from rec(a + [c], max(maximum, c))

    yield from rec([0], 0)


def compatible(labels, maps):
    return all(
        labels[x] != labels[y] or labels[f[x]] == labels[f[y]]
        for f in maps
        for x in range(len(labels))
        for y in range(len(labels))
    )


def coset_partition(labels):
    h = {x for x, c in enumerate(labels) if c == labels[0]}
    return all(a ^ b in h for a in h for b in h) and all(
        (labels[x] == labels[y]) == ((x ^ y) in h)
        for x in range(len(labels))
        for y in range(len(labels))
    )


def coordinate_partition(r, labels):
    essential = [
        i for i in range(r) if any(labels[x] != labels[x ^ (1 << i)] for x in range(len(labels)))
    ]
    return all(
        (labels[x] == labels[y]) == all(((x >> i) & 1) == ((y >> i) & 1) for i in essential)
        for x in range(len(labels))
        for y in range(len(labels))
    )


def check_partitions():
    counts = {}
    accepted = {}
    total = 0
    for r in range(4):
        n = 1 << r
        maps = {f: event_maps(r, f) for f in ("symmetric", "directed", "source")}
        numbers = {f: 0 for f in maps}
        accepted[r] = {f: [] for f in maps}
        for labels in partitions(n):
            total += 1
            predictions = {
                "symmetric": coset_partition(labels),
                "directed": coordinate_partition(r, labels),
                "source": len(set(labels)) in {1, n},
            }
            for family, events in maps.items():
                actual = compatible(labels, events)
                assert actual == predictions[family], (r, labels, family)
                if actual:
                    numbers[family] += 1
                    accepted[r][family].append(labels)
        counts[r] = numbers
    assert [counts[r]["symmetric"] for r in range(4)] == [1, 2, 5, 16]
    assert [counts[r]["directed"] for r in range(4)] == [1, 2, 4, 8]
    assert [counts[r]["source"] for r in range(4)] == [1, 2, 2, 2]
    return total, counts, accepted


def check_minimality(accepted):
    cases = 0
    for r in range(4):
        n = 1 << r
        for signature in product((0, 1), repeat=n):
            for family in ("symmetric", "directed", "source"):
                q = compile_labels(r, family, signature)
                assert certify(event_maps(r, family), q, signature)["ok"]
                for finer in accepted[r][family]:
                    if all(
                        finer[x] != finer[y] or signature[x] == signature[y]
                        for x in range(n)
                        for y in range(n)
                    ):
                        assert all(
                            finer[x] != finer[y] or q[x] == q[y] for x in range(n) for y in range(n)
                        )
                cases += 1
    return cases


def dense_likelihood(events, initial, sites):
    """Literal stochastic matrices; distinct from sparse quotient propagation."""
    a = list(initial)
    for weights, emissions in sites:
        p = row_matrix(events, weights, len(a))
        a = [sum(a[x] * p[x][y] for x in range(len(a))) * emissions[y] for y in range(len(a))]
    return sum(a)


def path_likelihood(events, initial, sites):
    n = len(initial)
    ps = [row_matrix(events, w, n) for w, _ in sites]
    ans = F(0)
    for path in product(range(n), repeat=len(sites) + 1):
        value = initial[path[0]]
        for t, (_, emission) in enumerate(sites):
            value *= ps[t][path[t]][path[t + 1]] * emission[path[t + 1]]
        ans += value
    return ans


def check_likelihoods():
    rng = random.Random(2009)
    cases = 0
    paths = 0
    for r in range(7):
        n = 1 << r
        for family in ("symmetric", "directed", "source"):
            events = event_maps(r, family)
            for trial in range(5):
                if family == "symmetric":
                    q0 = [(x & ((1 << max(0, r - 1)) - 1)).bit_count() % 2 for x in range(n)]
                elif family == "directed":
                    q0 = [x & ((1 << min(r, 2)) - 1) for x in range(n)]
                else:
                    q0 = [0] * n if trial % 2 == 0 else list(range(n))
                raw = [rng.randrange(1, 20) for _ in range(n)]
                initial = [F(x, sum(raw)) for x in raw]
                sites = []
                for t in range(4):
                    w = [F(rng.randrange(1, 5), max(1, len(events)) * 40) for _ in events]
                    values = [F(rng.randrange(1, 10), 10) for _ in range(max(q0) + 1)]
                    e = [values[c] for c in q0]
                    sites.append((w, e))
                sig = [tuple(e[x] for _, e in sites) for x in range(n)]
                labels = compile_labels(r, family, sig)
                cert = certify(events, labels, sig)
                assert cert["ok"]
                reps = cert["representatives"]
                agg = [sum(initial[x] for x in range(n) if labels[x] == c) for c in range(len(reps))]
                reduced = [(w, [e[x] for x in reps]) for w, e in sites]
                expected = dense_likelihood(events, initial, sites)
                assert expected == likelihood(cert["events"], agg, reduced)
                if r <= 2 and trial == 0:
                    assert expected == path_likelihood(events, initial, sites)
                    paths += 1
                cases += 1
    return cases, paths


def check_graph():
    # Time increases along tree edges and is constant along transfer arcs.
    edges = [
        ("r", "s"),
        ("r", "c"),
        ("s", "a"),
        ("s", "b"),
        ("a", "1"),
        ("a", "h1"),
        ("b", "2"),
        ("b", "h1"),
        ("c", "3"),
        ("c", "h2"),
        ("h1", "h2"),
        ("h2", "4"),
    ]
    time = {"r": 0, "s": 1, "a": 2, "b": 3, "h1": 3, "c": 4, "h2": 4}
    for x, y in edges:
        if (x, y) in {("b", "h1"), ("c", "h2")}:
            assert time[x] == time[y]
        else:
            assert time[x] < time.get(y, 5)
    vertices = {x for edge in edges for x in edge}
    assert len(vertices) == 11
    assert [
        (sum(v == y for _, y in edges), sum(v == x for x, _ in edges)) for v in ("r", "h1", "h2")
    ] == [(0, 2), (2, 1), (2, 1)]
    for v in ("s", "a", "b", "c"):
        assert (sum(v == y for _, y in edges), sum(v == x for x, _ in edges)) == (1, 2)

    def display(x):
        parent = {"h1": "b" if x & 1 else "a", "h2": "c" if x & 2 else "h1"}
        kept = [(a, b) for a, b in edges if b not in parent or parent[b] == a]

        def prune(v, active):
            assert v not in active, "A directed cycle would invalidate this display."
            if v in ("1", "2", "3", "4"):
                return v
            children = [prune(b, active | {v}) for a, b in kept if a == v]
            children = [c for c in children if c is not None]
            if not children:
                return None
            if len(children) == 1:
                return children[0]
            assert len(children) == 2
            return tuple(children)

        return prune("r", set())

    trees = [display(x) for x in range(4)]
    assert trees == [
        ((("1", "4"), "2"), "3"),
        (("1", ("2", "4")), "3"),
        (("1", "2"), ("3", "4")),
        (("1", "2"), ("3", "4")),
    ]
    labels = [0, 1, 2, 2]
    cert = certify(event_maps(2, "symmetric"), labels, trees)
    assert not cert["ok"] and cert["event"] == 1
    p = row_matrix(event_maps(2, "symmetric"), [F(1, 20), F(1, 10)], 4)
    assert p[2][0] == F(1, 10) and p[3][0] == 0
    # Common equal rates have extra lumpings, hence independent variation matters.
    for r in (2, 3, 4):
        hamming = [x.bit_count() for x in range(1 << r)]
        p = row_matrix(event_maps(r, "symmetric"), [F(1, 4 * r)] * r, 1 << r)
        for x in range(1 << r):
            for y in range(1 << r):
                if hamming[x] == hamming[y]:
                    for c in range(r + 1):
                        assert sum(p[x][z] for z in range(1 << r) if hamming[z] == c) == sum(
                            p[y][z] for z in range(1 << r) if hamming[z] == c
                        )
        assert not compatible(hamming, event_maps(r, "symmetric"))
    # Per-row valid source parameters can have a global sum much larger than 1/4.
    source = event_maps(3, "source")
    row_matrix(source, [F(1, 10)] * len(source), 8)
    validate_weights(source, [F(1, 10)] * len(source), 8)
    try:
        validate_weights(event_maps(2, "symmetric"), [F(3, 4), F(3, 4)], 4)
        raise AssertionError("Negative self-loop was not rejected.")
    except ValueError:
        pass
    return {"displays": trees, "obstruction": cert, "block_probabilities": ["1/10", "0"]}


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    total, counts, accepted = check_partitions()
    minimal = check_minimality(accepted)
    likelihoods, paths = check_likelihoods()
    graph = check_graph()
    from pathlib import Path

    example = json.loads((Path(__file__).parent / "example.json").read_text())
    example_result = solve(example)
    assert example_result["states_before"] == 8 and example_result["states_after"] == 2
    from test_beam import check

    print(
        json.dumps(
            {
                "partition_count": total,
                "accepted_partitions": counts,
                "minimal_emission_cases": minimal,
                "likelihood_cases": likelihoods,
                "explicit_path_cases": paths,
                "stacked_network": graph,
                "example_likelihood": example_result["likelihood"],
                "optimization": check(),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
