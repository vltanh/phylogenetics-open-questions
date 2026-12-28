"""Run exact checks for A2, its subdivisions and plane drawings."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

from cascade import check_cascade
from choices import check_choices

INPUT = {"a": (0, 2), "b": (0, 3), "c": (0, 4), "d": (1, 3), "e": (1, 6), "f": (3, 5)}
TAXA = tuple(f"x{i}" for i in range(7))
BOUNDARY = ("x0", "p", "x1", "x2", "x3", "q", "x4", "x5", "x6")
VERTICES = set(BOUNDARY)
CORE_LABELS = ("cb", "a", "ed", "a", "db", "f", "c", "f", "e", "be", "c")
ORDERED_EDGES = list(zip(BOUNDARY, BOUNDARY[1:] + BOUNDARY[:1])) + [("p", "q"), ("q", "x6")]
BITS = dict(zip(BOUNDARY, map(frozenset, ("", "bc", "abc", "abcde", "bcde", "ce", "cef", "ef", "e"))))
STANDARD_ORDER = ("cb", "a", "ed", "a", "bd", "f", "c", "f", "e", "eb", "c")


def crosses(a, b):
    i, j = INPUT[a]
    k, l = INPUT[b]
    return len({i, j, k, l}) == 4 and (i < k < j) != (i < l < j)


def incident(a, b):
    return crosses(a, b) or bool(set(INPUT[a]) & set(INPUT[b]))


def block_labels(word, cuts):
    return [set(word[k % len(word)] for k in range(i + 1, j + 1))
            for i, j in zip(cuts, cuts[1:] + (cuts[0] + len(word),))]


def check_a2():
    events = []
    for i, taxon in enumerate(TAXA):
        events.append(taxon)
        group = sorted((((b if i == a else a) - i) % 7, s) for s, (a, b) in INPUT.items()
                       if i in (a, b))
        events.extend(label for _, label in reversed(group))
    endpoint_word = "".join(token for token in events if token in INPUT)
    assert endpoint_word == "cbaedadbfcfe"
    for position, pseudo in reversed([(1, "p"), (7, "q")]):
        ends = [i for i, token in enumerate(events) if token in INPUT]
        events.insert(ends[position] + 1, pseudo)
    assert [x for x in events if x not in INPUT] == list(BOUNDARY)

    forest = {("a", "d"), ("a", "e"), ("b", "e"), ("c", "e"), ("c", "f")}
    assert {(a, b) for a, b in combinations(INPUT, 2) if crosses(a, b)} == forest
    cuts = (1, 7, 10)
    assert all(all(incident(a, b) for a, b in combinations(block, 2))
               for block in block_labels(endpoint_word, cuts))
    required = [(0, 4), (4, 9), (10, 11)]
    assert all(not incident(endpoint_word[i], endpoint_word[j]) for i, j in required)
    assert sum(j - i for i, j in required) == len({k for i, j in required for k in range(i, j)})
    for count in (1, 2):
        for smaller in combinations(range(len(endpoint_word)), count):
            assert any(any(not incident(a, b) for a, b in combinations(block, 2))
                       for block in block_labels(endpoint_word, smaller))
    greedy, block = [1], set()
    for k in range(2, 14):
        label = endpoint_word[k % 12]
        if any(not incident(label, old) for old in block):
            greedy.append((k - 1) % 12)
            block.clear()
        block.add(label)
    assert tuple(greedy) == cuts

    on = set()
    start = 0
    for k, event in enumerate(events):
        if event in INPUT:
            on.symmetric_difference_update([event])
        else:
            assert on == BITS[event]
            if k:
                assert "".join(events[start + 1:k]) == CORE_LABELS[BOUNDARY.index(event) - 1]
            start = k
    assert "".join(events[start + 1:]) == CORE_LABELS[8]
    part = {"p", "q", "x6"}
    projected = {
        s: {x for x in part if (s in BITS[x]) != (s in BITS["q"])} for s in INPUT
    }
    assert {s: support for s, support in projected.items() if support} == {
        "b": {"p"}, "e": {"p"}, "c": {"x6"},
    }
    assert all(set(tags) == BITS[x] ^ BITS[y] for (x, y), tags in zip(ORDERED_EDGES, CORE_LABELS))


def all_distances(vertices, edges):
    distance = {(x, y): 0 if x == y else float("inf") for x in vertices for y in vertices}
    for x, y, w in edges:
        distance[x, y] = distance[y, x] = min(distance[x, y], w)
    for z in vertices:
        for x in vertices:
            for y in vertices:
                distance[x, y] = min(distance[x, y], distance[x, z] + distance[z, y])
    return distance


def taxa_target(i, j, weights):
    return sum(weights[s] for s, (a, b) in INPUT.items() if (a < i <= b) != (a < j <= b))


def check_distances():
    rng = Random(310)
    vectors = [dict.fromkeys(INPUT, 1)] + [{s: rng.randint(1, 100) for s in INPUT} for _ in range(66)]
    vectors.append({s: Q(i + 1, 2*i + 3) for i, s in enumerate(INPUT)})
    for weights in vectors:
        edges = [(a, b, sum(weights[s] for s in tags))
                 for (a, b), tags in zip(ORDERED_EDGES, CORE_LABELS)]
        dist = all_distances(VERTICES, edges)
        for i, j in combinations(range(7), 2):
            assert dist[TAXA[i], TAXA[j]] == taxa_target(i, j, weights)
        expected = weights["d"] + weights["e"] + 2 * min(weights["a"], weights["b"])
        assert dist["p", "x3"] == expected
        for edge in edges:
            pruned = all_distances(VERTICES, [e for e in edges if e != edge])
            assert any(pruned[x, y] > dist[x, y] for x, y in combinations(TAXA, 2))


def refine(orders):
    parts = []
    positions = dict(BITS)
    for i, ((x, y), labels, order) in enumerate(zip(ORDERED_EDGES, CORE_LABELS, orders)):
        assert sorted(labels) == sorted(order)
        through = [x] + [(i, j) for j in range(1, len(order))] + [y]
        current = BITS[x]
        for a, b, s in zip(through, through[1:], order):
            current = current ^ {s}
            if b == y:
                assert current == BITS[y]
            else:
                positions[b] = current
            parts.append((i, a, b, s))
    return positions, parts


def check_cut_conditions(positions, pieces):
    for split in INPUT:
        pending = set(positions)
        groups = []
        while pending:
            anchor = pending.pop()
            group = [anchor]
            for v in group:
                for _, a, b, s in pieces:
                    if s == split:
                        continue
                    u = b if a == v else a if b == v else None
                    if u in pending:
                        pending.remove(u)
                        group.append(u)
            groups.append(set(group))
        a, b = INPUT[split]
        expected = frozenset(TAXA[a + 1:b + 1])
        assert len(groups) == 2 and all(g.intersection(TAXA) for g in groups)
        assert {frozenset(g & set(TAXA)) for g in groups} == {expected, frozenset(TAXA) - expected}


def check_all_subdivisions():
    weights = [dict.fromkeys(INPUT, 1), dict.fromkeys(INPUT, 0),
               {s: Q(i, i + 1) for i, s in enumerate(INPUT)}]
    def coarse(w):
        return all_distances(VERTICES, [(a, b, sum(w[s] for s in tags))
                                       for (a, b), tags in zip(ORDERED_EDGES, CORE_LABELS)])
    expected = [(w, coarse(w)) for w in weights]
    for order in product(*(permutations(tags) for tags in CORE_LABELS)):
        positions, parts = refine(order)
        check_cut_conditions(positions, parts)
        for w, d in expected:
            dist = all_distances(positions, [(a, b, w[s]) for _, a, b, s in parts])
            assert all(dist[key] == value for key, value in d.items())
        assert expected[0][1]["p", "x3"] == 4 and len(positions["p"] ^ positions["x3"]) == 2
        # Enumerate walks with no repeated label, regardless of cost.
        queue = [("p", frozenset())]
        for vertex, used in queue:
            assert vertex != "x3"
            for _, a, b, s in parts:
                if vertex in (a, b) and s not in used:
                    queue.append((b if vertex == a else a, used | {s}))


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def strictly_between(a, b, c):
    return (c not in (a, b) and turn(a, b, c) == 0
            and all(min(a[i], b[i]) <= c[i] <= max(a[i], b[i]) for i in range(2)))


def inside(point, cycle):
    winding = 0
    for a, b in cycle:
        if a[1] <= point[1] < b[1] and turn(a, b, point) > 0:
            winding += 1
        if b[1] <= point[1] < a[1] and turn(a, b, point) < 0:
            winding -= 1
    return winding != 0


def check_drawing():
    numerators = [(3, 4), (0, 5), (-3, 4), (-4, 3), (-4, -3), (-5, 0)]
    vectors = {s: (Q(a, 5), Q(b, 5)) for s, (a, b) in zip(INPUT, numerators)}
    assert all(turn((0, 0), x, y) != 0 for x, y in combinations(vectors.values(), 2))
    assert all(x * x + y * y == 1 for x, y in vectors.values())
    positions, pieces = refine(STANDARD_ORDER)
    locations = {v: tuple(sum(vectors[s][i] for s in profile) for i in range(2))
                 for v, profile in positions.items()}
    ids = list(TAXA) + ["p", "q", (0, 1), (2, 1), (4, 1), (9, 1)]
    assert [(5*locations[v][0], 5*locations[v][1]) for v in ids] == [
        (0, 0), (0, 13), (-8, 13), (-11, 9), (-12, 1), (-9, -3), (-4, -3),
        (-3, 9), (-7, 1), (-3, 4), (-4, 10), (-11, 4), (-7, 6)]
    assert len(set(locations.values())) == len(positions)
    for _, a, b, _ in pieces:
        assert all(turn(locations[a], locations[b], pt) for v, pt in locations.items() if v not in (a, b))
    segments = [(i, locations[a], locations[b]) for i, a, b, _ in pieces]
    for (_, a, b), (_, c, d) in combinations(segments, 2):
        assert not any(strictly_between(x, y, p) for x, y, p in
                       [(a, b, c), (a, b, d), (c, d, a), (c, d, b)])
        assert not (turn(a, b, c) * turn(a, b, d) < 0 and turn(c, d, a) * turn(c, d, b) < 0)
    cycle = [(a, b) for i, a, b in segments if i < 9]
    for i, a, b in segments:
        if i >= 9:
            assert inside(tuple((a[j] + b[j]) / 2 for j in range(2)), cycle)
    check_choices(BITS, ORDERED_EDGES, CORE_LABELS, vectors, STANDARD_ORDER)
    check_choices(BITS, ORDERED_EDGES, CORE_LABELS, dict.fromkeys(INPUT, (1, 0)))


def check_steps():
    pairs = [(0, 1), (1, 0), (1, 2), (2, 3), (3, 0), (4, 1),
             (4, 5), (5, 0), (0, 4), (1, 4), (6, 2)]

    def steps(x, target, skip=None):
        for i, ((a, b), labels) in enumerate(zip(ORDERED_EDGES, CORE_LABELS)):
            if i != skip and x in (a, b) and set(labels) <= BITS[x] ^ BITS[target]:
                yield b if x == a else a

    rows = ["*p1qq6006", "p*12q401p", "p2*2q4q13", "623*q4qX3",
            "6p3q*45q4", "6p3q5*504", "6p3qq6*06"]
    for target, row in zip(TAXA, rows):
        allowed = VERTICES - ({"p"} if target == "x3" else set())
        for x, k in zip(TAXA + ("p", "q"), row):
            if x == target:
                assert k == "*"
            elif x in allowed:
                y = TAXA[int(k)] if k.isdigit() else k
                assert y in allowed and y in steps(x, target)
            else:
                assert k == "X"
    for i, (a, b) in enumerate(pairs):
        region = {TAXA[a], "p"} if i == 9 else {TAXA[a]}
        assert TAXA[b] not in region
        assert all(set(steps(x, TAXA[b], i)) <= region for x in region)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so Python assertions are active.")
    check_cascade()
    print("Nested A2 call, face tests, perimeter, leaves, distances and failed cuts verified.")
    check_a2()
    check_steps()
    check_distances()
    check_all_subdivisions()
    print("Metric realization, pruning, exact excess and split components verified.")
    check_drawing()
    print("Planar unit drawing and Boolean conflict criterion verified.")
