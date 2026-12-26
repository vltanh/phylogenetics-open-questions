"""Exhaustive small path, local barrier, edit-distance and covariance checks."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


X, Y, P = 0, 1, 2
PAM = {("A", "A"): 2, ("W", "W"): 17, ("A", "W"): -6, ("W", "A"): -6}
STEPS = {
    (P,): ((X, Y), (Y, X)),
    (X, Y): ((P,),),
    (Y, X): ((P,),),
    (X, P): ((P, X),),
    (Y, P): ((P, Y),),
    (P, X): ((X, P),),
    (P, Y): ((Y, P),),
}


@cache
def paths(i, j):
    if i == j == 0:
        return ((),)
    choices = []
    if i:
        choices.extend((X,) + tail for tail in paths(i - 1, j))
    if j:
        choices.extend((Y,) + tail for tail in paths(i, j - 1))
    if i and j:
        choices.extend((P,) + tail for tail in paths(i - 1, j - 1))
    return tuple(choices)


def neighbors(path):
    for i in range(len(path)):
        for width in (1, 2):
            for replacement in STEPS.get(path[i:i + width], ()):
                yield path[:i] + replacement + path[i + width:]


def letters(n, path):
    first, second = "W" * n + "A" * (2 * n), "A" * (2 * n) + "W" * n
    i = j = 0
    row1, row2 = [], []
    for step in path:
        row1.append("-" if step == Y else first[i])
        row2.append("-" if step == X else second[j])
        i += step != Y
        j += step != X
    assert i == j == 3 * n
    return "".join(row1), "".join(row2)


def score(rows, gap=3):
    pairs = Counter(zip(*rows))
    direct = sum(qty * (gap if "-" in pair else -PAM[pair]) for pair, qty in pairs.items())
    return direct, pairs[("A", "A")], pairs[("W", "W")]


def reached(start, graph, energy, threshold):
    done = {start}
    queue = deque([start])
    while queue:
        for nxt in graph[queue.popleft()]:
            if energy[nxt] <= threshold and nxt not in done:
                done.add(nxt)
                queue.append(nxt)
    return done


def edit(a, b, artificial_gap):
    previous = [i * artificial_gap for i in range(len(b) + 1)]
    for i, x in enumerate(a, start=1):
        current = [i * artificial_gap]
        for j, y in enumerate(b, start=1):
            current.append(min(previous[j] + artificial_gap, current[-1] + artificial_gap,
                               previous[j - 1] + (x != y)))
        previous = current
    return previous[-1]


def exact_cooling(graph, energy, initial, threshold, scales):
    """scale at step i is exp(-beta_i); proposals are symmetric via null padding."""
    cap = max(len(edges) for edges in graph.values())
    old = {initial: Q(1)}
    success = Q(0)
    for scale in scales:
        new = defaultdict(Q)
        for x, mass in old.items():
            remains = Q(1)
            for y in graph[x]:
                move = scale ** max(0, energy[y] - energy[x]) / cap
                remains -= move
                if energy[y] >= threshold:
                    success += move * mass
                else:
                    new[y] += move * mass
            new[x] += remains * mass
        old = new
        assert success + sum(old.values()) == 1
    return success


def check_geometry():
    count_paths = count_edges = count_distances = count_cooling = 0
    for n in (1, 2):
        states = paths(3 * n, 3 * n)
        count_paths += len(states)
        rows = {path: letters(n, path) for path in states}
        graph = {path: frozenset(neighbors(path)) for path in states}
        data = {path: score(row) for path, row in rows.items()}
        energy = {path: value[0] for path, value in data.items()}
        initial = (P,) * (3 * n)
        optimal = (Y,) * (2 * n) + (P,) * n + (X,) * (2 * n)
        bad = (X,) * n + (P,) * (2 * n) + (Y,) * n
        assert energy[initial] == 10 * n
        assert energy[optimal] == -5 * n
        assert energy[bad] == 2 * n
        assert [path for path in states if energy[path] <= -5 * n] == [optimal]
        assert max(energy.values()) == 18 * n
        for path, (cost, a, w) in data.items():
            assert cost == 18 * n - 8 * a - 23 * w and a * w == 0
            for nxt in graph[path]:
                assert path in graph[nxt]
                assert abs(data[nxt][2] - w) <= 1
                assert not (a and data[nxt][2])
                count_edges += 1
            if w == 0:
                for r in (2, 8):
                    row_err = sum(edit(a, b, r) for a, b in zip(rows[path], rows[optimal]))
                    assert Q(row_err, 2) >= Q(n) / (2 + Q(4, r))
                    count_distances += 1
        for start in (initial, bad):
            assert not any(data[p][2] for p in reached(start, graph, energy, 18 * n - 1))
            assert len(reached(start, graph, energy, 18 * n)) == len(states)
        for height in sorted(set(energy.values())):
            connected = reached(optimal, graph, energy, height)
            assert all(path in connected for path in states
                       if energy[path] == height and data[path][2] > 0)
        if n == 1:
            gate_count = sum(cost >= 18 * n for cost in energy.values())
            for scales in ((Q(1, 2),) * 8, (Q(1, 2),) * 4 + (Q(1, 3),) * 4,
                           (Q(1, 3),) * 4 + (Q(1, 5),) * 4):
                success = exact_cooling(graph, energy, initial, 18 * n, scales)
                assert 0 < success <= len(scales) * gate_count * scales[0] ** (8 * n)
                count_cooling += 1
    return count_paths, count_edges, count_distances, count_cooling


def check_covariance():
    links = tuple(combinations(range(4), 2))
    graphs = [frozenset(e for i, e in enumerate(links) if mask & (1 << i))
              for mask in range(2 ** len(links))]
    audited = 0
    for p in (Q(1, 2), Q(1, 3)):
        prob = {"A": p, "W": 1 - p}
        words = tuple(product(prob, repeat=4))
        weights = tuple(prod(prob[letter] for letter in word) for word in words)
        d = {pair: -value for pair, value in PAM.items()}
        mean = sum(prob[a] * prob[b] * d[a, b] for a, b in d)
        first = {a: sum(prob[b] * d[a, b] for b in prob) - mean for a in prob}
        v1 = sum(prob[a] * first[a] ** 2 for a in prob)
        v2 = sum(prob[a] * prob[b] * (d[a, b] - mean - first[a] - first[b]) ** 2 for a, b in d)
        profiles = []
        for graph in graphs:
            values = [sum(d[word[i], word[j]] for i, j in graph) for word in words]
            average = sum(a * b for a, b in zip(weights, values))
            degrees = Counter(i for edge in graph for i in edge)
            profiles.append((graph, [v - average for v in values], degrees))
        for a, b in product(profiles, repeat=2):
            edges_a, values_a, deg_a = a
            edges_b, values_b, deg_b = b
            actual = sum(q * x * y for q, x, y in zip(weights, values_a, values_b))
            expected = v1 * sum(deg_a[i] * deg_b[i] for i in range(4))
            expected += v2 * len(edges_a & edges_b)
            assert actual == expected
            audited += 1
    return audited


def prod(values):
    running = Q(1)
    for value in values:
        running *= value
    return running


if __name__ == "__main__":
    states, edges, distances, cooling = check_geometry()
    covariance = check_covariance()
    print(f"Checked {states} alignment states, {edges} directed moves, {distances} row-distance "
          f"bounds, {cooling} finite cooling schedules, and {covariance} exact covariances.")
