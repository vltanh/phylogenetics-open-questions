"""Independent literal gap-run scoring of all small profile paths."""
from itertools import product
from random import Random

from solver import Certificate, PairEnvelope, ProfilePair, Regimes, exact_merge


def paths(i, j):
    if i == 0 and j == 0:
        yield []
    if i and j:
        for rest in paths(i - 1, j - 1):
            yield [(1, 1)] + rest
    if i:
        for rest in paths(i - 1, j):
            yield [(1, 0)] + rest
    if j:
        for rest in paths(i, j - 1):
            yield [(0, 1)] + rest


def literal_profile(P, path):
    """Materialize projected row alignments, delete double gaps, then price runs."""
    result = 0
    for a, row_a in enumerate(P.left):
        for b, row_b in enumerate(P.right):
            left, right = 0, 0
            aligned = []
            for da, db in path:
                u, v = row_a[left] if da else "-", row_b[right] if db else "-"
                if u != "-" or v != "-":
                    aligned.append((u, v))
                left, right = left + da, right + db
            assert (left, right) == (len(row_a), len(row_b))
            cost = 0
            orient = None
            length = 0
            for u, v in aligned + [("#", "#")]:
                if u == "-":
                    direction = "left"
                elif v == "-":
                    direction = "right"
                else:
                    direction = None
                    if u != "#":
                        cost += P.substitution(u, v)
                if direction != orient:
                    if length:
                        cost += max(-(slope * length + opening)
                                    for slope, opening in P.machine.lines)
                    orient = direction
                    length = 0
                if orient is not None:
                    length += 1
            result += P.weights[a][b] * cost
    return result


def edge_occurrences(path):
    i, j = 0, 0
    out = {(0, 0, (0, 0))}
    for a, b in path:
        out.add((i, j, (a, b)))
        i, j = i + a, j + b
        out.add((i, j, (0, 0)))
    return out


def sub(a, b):
    return 7 if a == b else -12


def random_profile(rng, width, depth):
    uncommon = [rng.randrange(2) == 1 for _ in range(width)]
    return ["".join(rng.choice("AB") if i == 0 or uncommon[j] else "-"
                    for j in range(width)) for i in range(depth)]


def verify_pair_tables():
    count = 0
    for i, j in product(range(4), repeat=2):
        a, b = "ABB"[:i], "BAA"[:j]
        lines = ((5, 4), (2, 7), (0, 11))
        P = ProfilePair([a], [b], [[1]], lines, sub)
        table = PairEnvelope(a, b, Regimes(lines), sub)
        expected = {}
        for path in paths(i, j):
            score = literal_profile(P, path)
            for edge in edge_occurrences(path):
                expected[edge] = max(expected.get(edge, float("-inf")), score)
        for (x, y, delta), score in expected.items():
            assert table.through((x, y), delta) == score
            count += 1
        assert table.optimum == max(expected.values())
    print(f"{count} pairwise prefix/suffix through-edge and through-node values checked")


def verify_profiles():
    rng = Random(928342)
    case_count, path_count, edge_count, certified = 0, 0, 0, 0
    for _ in range(96):
        i, j = rng.randrange(1, 4), rng.randrange(1, 4)
        m, n = rng.randrange(1, 5), rng.randrange(1, 5)
        A, B = random_profile(rng, i, m), random_profile(rng, j, n)
        weights = [[rng.randrange(4) for _ in range(n)] for _ in range(m)]
        P = ProfilePair(A, B, weights, ((5, 1), (1, 7)), sub)
        bound = Certificate(P)
        brute = [(literal_profile(P, path), path) for path in paths(i, j)]
        case_count += 1
        path_count += len(brute)
        opt = max(score for score, _ in brute)
        score, winner, _ = exact_merge(P)
        assert score == opt == literal_profile(P, winner)
        assert bound.upper >= score
        best_through = {}
        for score, path in brute:
            for u, v, move in edge_occurrences(path):
                if move != (0, 0):
                    edge = (u, v, move)
                    best_through[edge] = max(best_through.get(edge, float("-inf")), score)
        for (u, v, move), value in best_through.items():
            assert bound.edge_upper((u, v), move) >= value
            edge_count += 1
        anchors = [(u, v) for u, v, move in edge_occurrences(winner)
                   if move == (1, 1) and bound.certifies(u, v, opt)]
        for u, v in anchors:
            assert all((u, v, (1, 1)) in edge_occurrences(path)
                       for value, path in brute if value == opt)
        anchored, _, _ = exact_merge(P, anchors)
        assert anchored == opt
        certified += len(anchors)
    print(f"{case_count} exact profile optima across {path_count} literal paths")
    print(f"{edge_count} admissible profile edge bounds and {certified} strict anchors checked")


def large_gap_and_grouping():
    p = ProfilePair(["A" * 33], ["A"], [[1]], ((2, 18), (1, 43)), sub)
    brute = max(literal_profile(p, path) for path in paths(p.i, p.j))
    assert exact_merge(p)[0] == brute == 7 - (32 + 43)
    n = 18
    p = ProfilePair(["A" * n] * 10, ["A" * n] * 12, [[1] * 12 for _ in range(10)],
                    ((2, 18), (1, 43)), sub)
    assert len(p.groups) == 1 and p.joint_states == 5
    current = [(1, 1)] * n
    incumbent = literal_profile(p, current)
    cert = Certificate(p)
    assert cert.upper == incumbent
    anchors = [(i, i) for i in range(n) if cert.certifies(i, i, incumbent)]
    assert len(anchors) == n
    _, _, bare = exact_merge(p)
    score, path, restricted = exact_merge(p, anchors)
    assert score == incumbent and path == current and restricted < bare
    print(f"Long gap checked; duplicate-pattern case used five states and {bare} → {restricted} coordinates")


def verify_block_factorization():
    profile = ProfilePair(["A-", "-A"], ["AA"], [[1], [1]], ((5, 1), (1, 7)), sub)
    # The first pair resets only on the first diagonal, the second only on the second.
    block = [((0, 0), (1, 1)), ((1, 1), (1, 1))]
    matrix = []
    for initial in range(profile.joint_states):
        costs = [float("-inf")] * profile.joint_states
        costs[initial] = 0
        for x, move in block:
            costs, _ = profile.machine.transform(costs, profile.factors(x, move))
        matrix.append(costs)
    baseline = matrix[0]
    target = next(i for i, cost in enumerate(baseline) if cost != float("-inf"))
    for costs in matrix:
        offset = costs[target] - baseline[target]
        assert costs == [value + offset for value in baseline]
    print("Synchronized block factorization checked at all 625 boundary state pairs")


def verify_nonreset():
    p = ProfilePair(["AAA"], ["-C", "BC"], [[1, 1]], ((5, 1), (2, 8)), sub)
    path = [(1, 0), (1, 1), (1, 0), (0, 1)]
    intact = literal_profile(p, path)
    left = ProfilePair(["AA"], ["-", "B"], [[1, 1]], p.machine.lines, sub)
    right = ProfilePair(["A"], ["C", "C"], [[1, 1]], p.machine.lines, sub)
    reset = literal_profile(left, path[:2]) + literal_profile(right, path[2:])
    assert intact > reset
    print(f"One null-containing anchor fails to reset the gap: {intact} versus {reset}")


if __name__ == "__main__":
    verify_pair_tables()
    verify_profiles()
    large_gap_and_grouping()
    verify_block_factorization()
    verify_nonreset()
