"""Cross-check recognition against graphs with independently assigned characters."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from pathlib import Path

from recognize import decorate, exact, explanations, screen, supports
from verify import network, normal_reach, possible_sites, power, valid, valid_character
from solve import exact_attachments


def graphs(n):
    """Choose all possible sets of earlier parents and test each graph separately."""
    vertices = set(range(n))
    options = [list(combinations(range(v), 1)) + list(combinations(range(v), 2))
               for v in range(1, n)]
    for choices in product(*options):
        arcs = [(p, v) for v, ps in enumerate(choices, 1) for p in ps]
        if not valid(vertices, arcs, vertices, 0):
            continue
        ps, cs = network(vertices, arcs)
        samples = {0} | {v for v in vertices if len(cs[v]) < 2}
        markers = possible_sites(vertices, ps, 0)
        choices = sorted(vertices - samples)
        for j in range(len(choices) + 1):
            for extra in combinations(choices, j):
                X = samples | set(extra)
                if valid(vertices, arcs, X, 0):
                    yield vertices, X, ps, cs, markers


def canonical(ps, labels):
    """A complete graph invariant fixing the ordered observed labels."""
    hidden = set(range(len(ps))) - set(labels)

    def code(order):
        positions = {v: i for i, v in enumerate(order)}
        return tuple(tuple(sorted(positions[p] for p in ps[v])) for v in order)

    return min(code(labels + other) for other in permutations(hidden))


def across_graphs():
    counts = Counter()
    for n in range(1, 7):
        for V, X, ps, cs, markers in graphs(n):
            counts["sampled graphs"] += 1
            # Give each normal nonroot vertex a marker. Allow empty origins
            # at hybrids. All legal transmission patterns are enumerated.
            choices = [markers[o] + ([None] if len(ps[o]) == 2 else []) for o in range(1, n)]
            for state in product(*choices):
                actual = {v: {i for i, col in enumerate(state, 1) if col and v in col} for v in V}
                sources = {v: ({v} if v > 0 and state[v - 1] else set()) for v in V}
                rows = {v: actual[v] for v in X}
                result = decorate(rows, list(range(n)), ps)
                assert result == (actual, sources)
                counts["recovered decorations"] += 1
                patterns = set(supports(rows).values())
                hybrids = {v for v in V if len(ps[v]) == 2}
                k = len(X)
                assert len(hybrids) <= max(0, k - 3)
                assert n <= max(1, 2 * k - 2 + len(hybrids))
                assert n <= 1 + len(hybrids) + len(patterns)
                active = all(sources[p] for h in hybrids for p in ps[h])
                calls = screen(rows)
                assert calls["hybrid_exists_if_compatible"] == bool(hybrids)
                for x, p, q in calls["forced_if_compatible"]:
                    assert ps[x] == {p, q} and cs[p] == cs[q] == {x}
                    counts["isolated crossings"] += 1
                if active:
                    expected = []
                    for x in sorted(hybrids & X):
                        p, q = sorted(ps[x])
                        if not cs[x] and cs[p] == cs[q] == {x} and actual[p] | actual[q] <= actual[x]:
                            expected.append([x, p, q])
                    assert calls["terminal_if_compatible_and_active"] == expected
                    counts["active full transmissions"] += len(expected)
                for i, Y in supports(rows).items():
                    assert i in sources[i]
                    if len(Y) == 2:
                        for x in Y:
                            p = next(iter(Y - {x}))
                            if active and actual[p] < actual[x]:
                                assert i == p
                                counts["oriented markers"] += 1
                            if x in hybrids and not cs[x]:
                                assert i in ps[x] and p in normal_reach(ps, cs, i)
    return counts


def all_tables(k, m):
    """Check each sampled table by enumeration of topologies, origins and carriers."""
    expected = defaultdict(set)
    # For these instances the sample bound and number of columns suffice.
    for n in range(k, min(k + m, 3 * k - 2) + 1):
        for V, X, ps, _, markers in graphs(n):
            if len(X) != k:
                continue
            normals = {v for v in V if len(ps[v]) == 1}
            if len(normals) > m:
                continue
            options = [(None, set())] + [(o, S) for o in markers for S in markers[o]]
            for assignment in product(options, repeat=m):
                if not normals <= {o for o, _ in assignment}:
                    continue
                rows = {v: sum(1 << i for i, (_, S) in enumerate(assignment) if v in S) for v in X}
                for perm in permutations(sorted(X - {0})):
                    labels = (0,) + perm
                    expected[tuple(rows[v] for v in labels)].add(canonical(ps, labels))
    counts = Counter()
    for masks in product(range(2 ** m), repeat=k - 1):
        key = (0,) + masks
        table = {v: [i for i in range(m) if key[v] & (1 << i)] for v in range(k)}
        actual = {canonical(w["parents"], tuple(range(k))) for w in explanations(table, 0)}
        assert actual == expected[key], (table, actual ^ expected[key])
        counts["tables"] += 1
        counts["explanations up to hidden renaming"] += len(actual)
        counts["hidden explanations"] += sum(len(g) > k for g in actual)
        counts["incompatible"] += not actual
    return counts


def check_witness(rows, root, w):
    V = set(w["order"])
    labels, ps = w["labels"], w["parents"]
    arcs = [(u, v) for v, parents in enumerate(ps) for u in parents]
    assert set(labels) == set(rows) and len(set(labels.values())) == len(labels)
    assert valid(V, arcs, set(labels.values()), labels[root])
    parents, _ = network(V, arcs)
    mutated, source = w["genomes"], w["origins"]
    for x, v in labels.items():
        assert set(mutated[v]) == set(rows[x])
    for i in set().union(*source, *mutated):
        o, = [v for v in V if i in source[v]]
        assert valid_character(parents, labels[root], o, {v for v in V if i in mutated[v]})
    assert all(source[v] for v in V if len(parents[v]) == 1)


def hidden_insertions():
    counts = Counter()
    for n in range(4, 6):
        for V, X, ps, _, markers in graphs(n):
            if V == X:
                continue
            arcs = [(u, v) for v in ps for u in ps[v]]
            choices = [markers[o] + ([None] if len(ps[o]) == 2 else []) for o in range(1, n)]
            for state in product(*choices):
                old = {i: set(col) for i, col in enumerate(state, 1) if col}
                rows = {v: {i for i in old if v in old[i]} for v in V}
                for new in power([*old, n]):
                    predicted = exact_attachments(rows, arcs, n, new)
                    expected = {1: [], 2: []}
                    for size in (1, 2):
                        if size == 1 and n not in new:
                            continue
                        for pair in combinations(range(n), size):
                            edges = arcs + [(u, n) for u in pair]
                            if not valid(V | {n}, edges, X | {n}, 0):
                                continue
                            updated, _ = network(V | {n}, edges)
                            if all(valid_character(updated, 0, i, old.get(i, set()) | ({n} if i in new else set()))
                                   for i in old.keys() | new):
                                expected[size].append(pair[0] if size == 1 else pair)
                                if set(pair) - X:
                                    counts["legal attachments with hidden parents"] += 1
                    assert predicted["normal_candidates"] == expected[1]
                    assert predicted["hybrid_candidates"] == expected[2]
                    counts["fixed-backbone tables"] += 1
    return counts


def fixtures():
    instances = {
        "forced": [[], [0], [1], [0, 1]],
        "excluded": [[], [0], [1], [2]],
        "incompatible": [[], [0], [], [0, 1]],
        "ambiguous": [[], [0], [1], [0, 1], [0, 1], [0, 1]],
    }
    def query(rows, x, p, q, expected):
        table = dict(enumerate(rows))
        answer = exact(table, 0, x, p, q)
        assert answer["status"] == expected
        for key, w in answer["witnesses"].items():
            check_witness(table, 0, w)
            assert (key == "with") == (set(w["parents"][x]) == {p, q})

    for expected, rows in instances.items():
        query(rows, len(rows) - 1, 1, 2, expected)
    query([[], [0], [0, 1, 2], [0, 3], [0, 4], [1, 3], [2, 4]], 5, 2, 3, "ambiguous")
    query([[], [0], [1], [0, 1], [2], [2]], 3, 1, 2, "forced")

    def check_graph(rows, ps, order, active):
        table = dict(enumerate(rows))
        parents = dict(enumerate(ps))
        ans = decorate(table, order, parents)
        assert ans is not None
        _, sources = ans
        assert all(sources[p] for h in parents if len(ps[h]) == 2 for p in ps[h]) == active
        return screen(table)

    rows = [[], [2], [3], [2, 3], [2, 3], [0], [1], [0, 1]]
    query(rows, 7, 5, 6, "ambiguous")
    shared = [[], [0], [0], [1, 2], [1, 2]]
    a = check_graph(rows, shared + [[0], [0], [5, 6]], list(range(8)), True)
    b = check_graph(rows, shared + [[7, 3], [8, 4], [8], [0]], [0, 1, 2, 3, 4, 8, 7, 5, 6], False)
    assert a == b and [7, 5, 6] in a["terminal_if_compatible_and_active"]
    stack = [[], [0], [0], [1, 2], [0], [3, 4]]
    result = check_graph([[], [2], [3], [0, 2, 3], [1], [0, 1, 2, 3]], stack, list(range(6)), True)
    assert [5, 3, 4] in result["terminal_if_compatible_and_active"]
    result = check_graph([[], [0], [1], [0, 1], [2], [2]], stack, list(range(6)), False)
    assert result["forced_if_compatible"] == [[3, 1, 2]]
    return sorted(instances)


def main():
    table = {0: set(), 4: {1, 2, 4}, 5: {1, 3, 5}, 6: {1, 2, 3}}
    assert len(set(supports(table).values())) == 5
    assert any(len(graph["parents"]) == 7 for graph in explanations(table, 0))
    data = {
        "source models": across_graphs(),
        "search 3 labels 3 sites": all_tables(3, 3),
        "search 4 labels 2 sites": all_tables(4, 2),
        "search 4 labels 3 sites": all_tables(4, 3),
        "search 5 labels 2 sites": all_tables(5, 2),
        "insertion": hidden_insertions(),
        "queries": fixtures(),
    }
    text = json.dumps(data, indent=2, sort_keys=True) + "\n"
    print(text, end="")
    path = Path(__file__).with_name("results.json")
    if path.read_text() != text:
        raise SystemExit("Enumerated examples differ from results.json")


if __name__ == "__main__":
    main()
