"""Affine WSP alignment with hard fragment anchors, DCA cuts, and certificates."""

from collections import defaultdict
from itertools import combinations, groupby, product
from json import dumps, load
from math import inf
from pathlib import Path
from random import Random
from sys import argv


def pair_steps(words, scoring, i, j, mode):
    mismatch, opening, extension = scoring
    left, right = words
    if i < len(left):
        yield (i + 1, j, 1), extension + (opening if mode != 1 else 0)
    if j < len(right):
        yield (i, j + 1, 2), extension + (opening if mode != 2 else 0)
    if i < len(left) and j < len(right):
        yield (i + 1, j + 1, 0), mismatch if left[i] != right[j] else 0


def best_two(values):
    first, second = (inf, None), (inf, None)
    for key, value in values:
        if value < first[0]:
            first, second = (value, key), first
        elif value < second[0]:
            second = value, key
    return first, second


def excluding(top, key):
    (best, label), (alternative, _) = top
    return alternative if label == key else best


def paired_tables(words, scoring, *, complements=True):
    m, n = map(len, words)
    coordinates = list(product(range(m + 1), range(n + 1)))
    front = defaultdict(lambda: inf, {(0, 0, 0): 0})
    back = {(m, n, mode): 0 for mode in range(3)}
    for i, j in coordinates:
        for mode in range(3):
            for target, cost in pair_steps(words, scoring, i, j, mode):
                front[target] = min(front[target], front[i, j, mode] + cost)
    for i, j in reversed(coordinates[:-1]):
        for mode in range(3):
            back[i, j, mode] = min(
                cost + back[target] for target, cost in pair_steps(words, scoring, i, j, mode)
            )
    through = {
        (i, j): min(front[i, j, mode] + back[i, j, mode] for mode in range(3))
        for i, j in coordinates
    }
    optimum = through[m, n]
    if not complements:
        return optimum, through
    ranked = [[] for _ in range(m + n + 1)]
    skipped = [inf] * (m + n + 1)
    choices = [dict() for _ in range(m + 1)]
    for i, j in coordinates:
        ranked[i + j].append(((i, j), through[i, j]))
        for mode in range(3):
            for target, cost in pair_steps(words, scoring, i, j, mode):
                ii, jj, _ = target
                if ii == i:
                    continue
                value = front[i, j, mode] + cost + back[target]
                label = jj if jj > j else 0
                choices[ii][label] = min(choices[ii].get(label, inf), value)
                if jj > j:
                    skipped[i + j + 1] = min(skipped[i + j + 1], value)
    best_ranked = [best_two(items) for items in ranked]
    best_matches = [best_two(items.items()) for items in choices]
    avoid_vertex = {
        (i, j): min(skipped[i + j], excluding(best_ranked[i + j], (i, j)))
        for i, j in coordinates
    }
    avoid_match = {
        (i, j): excluding(best_matches[i], j)
        for i in range(1, m + 1)
        for j in range(1, n + 1)
    }
    return optimum, avoid_vertex, avoid_match


def ordered_fragments(words, length):
    """High-scoring exact local fragments, unique in every input row."""
    occurrences = []
    for word in words:
        per_row = defaultdict(list)
        for start in range(len(word) - length + 1):
            per_row[word[start : start + length]].append(start)
        occurrences.append(per_row)
    seeds = sorted(
        tuple(per_row[fragment][0] for per_row in occurrences)
        for fragment in occurrences[0]
        if all(len(per_row.get(fragment, ())) == 1 for per_row in occurrences)
    )
    count = [1] * len(seeds)
    predecessor = [None] * len(seeds)
    for i, seed in enumerate(seeds):
        for j, previous in enumerate(seeds[:i]):
            if all(a + length <= b for a, b in zip(previous, seed)) and count[j] + 1 > count[i]:
                count[i] = count[j] + 1
                predecessor[i] = j
    chain = []
    i = max(range(len(seeds)), key=count.__getitem__) if seeds else None
    while i is not None:
        chain.append((seeds[i], length))
        i = predecessor[i]
    return tuple(reversed(chain))


def split_region(words, begin, end, pairs, weights, scoring, limit, radius):
    lengths = tuple(b - a for a, b in zip(begin, end))
    pivot = max(range(len(words)), key=lengths.__getitem__)
    if lengths[pivot] <= limit:
        return [(begin, end, False)]
    slices = tuple(word[a:b] for word, a, b in zip(words, begin, end))
    tables = {pair: paired_tables(tuple(slices[i] for i in pair), scoring, complements=False)
              for pair in pairs}
    midpoint = lengths[pivot] // 2
    alternatives = []
    for row, size in enumerate(lengths):
        if row == pivot:
            alternatives.append((midpoint,))
            continue
        a, b = sorted((row, pivot))
        _, through = tables[a, b]
        # A reference-pair minimizer restricts the candidate set.
        center = min(range(size + 1), key=lambda j: through[
            (midpoint, j) if a == pivot else (j, midpoint)
        ])
        alternatives.append(range(max(0, center - radius), min(size, center + radius) + 1))
    def penalty(offsets):
        return sum(
            weight * (tables[a, b][1][offsets[a], offsets[b]] - tables[a, b][0])
            for (a, b), weight in zip(pairs, weights)
        )
    offset = min(product(*alternatives), key=penalty)
    cut = tuple(a + b for a, b in zip(begin, offset))
    return (split_region(words, begin, cut, pairs, weights, scoring, limit, radius)
            + split_region(words, cut, end, pairs, weights, scoring, limit, radius))


def zipper_plan(words, anchors, pairs, weights, scoring, limit, radius=1):
    pieces = []
    previous = (0,) * len(words)
    finish = tuple(map(len, words))
    for begin, size in anchors:
        end = tuple(start + size for start in begin)
        if len(begin) != len(words) or size < 1 or any(
            not a <= b <= c for a, b, c in zip(previous, begin, finish)
        ) or any(a > b for a, b in zip(end, finish)):
            raise ValueError("Anchors must be positive-length, ordered, and disjoint in each row")
        pieces.extend(split_region(words, previous, begin, pairs, weights, scoring, limit, radius))
        for offset in range(size):
            before = tuple(start + offset for start in begin)
            after = tuple(start + 1 for start in before)
            pieces.append((before, after, True))
        previous = end
    pieces.extend(split_region(words, previous, finish, pairs, weights, scoring, limit, radius))
    return tuple(pieces)


def moves(width):
    return tuple(bits for bits in product((0, 1), repeat=width) if any(bits))


def advance(words, pairs, weights, scoring, here, state, move):
    mismatch, opening, extension = scoring
    cost = 0
    modes = []
    for (i, j), weight, previous in zip(pairs, weights, state):
        a, b = move[i], move[j]
        if a and b:
            cost += weight * mismatch * (words[i][here[i]] != words[j][here[j]])
            modes.append(0)
        elif a or b:
            mode = 1 if a else 2
            cost += weight * (extension + opening * (mode != previous))
            modes.append(mode)
        else:
            modes.append(previous)
    return tuple(modes), cost


def exact_tiles(words, pairs, weights, scoring, pieces):
    initial = ((0,) * len(words), (0,) * len(pairs))
    costs = {initial[1]: 0}
    moveset = moves(len(words))
    parent = {}
    visited = 0
    for begin, end, forced in pieces:
        if begin == end:
            continue
        state_by_coordinate = defaultdict(dict, {begin: costs})
        coordinates = product(*(range(a, b + 1) for a, b in zip(begin, end)))
        for here in coordinates:
            current = state_by_coordinate[here]
            visited += len(current)
            if here == end or not current:
                continue
            changes = ((1,) * len(words),) if forced else moveset
            for move in changes:
                target = tuple(a + b for a, b in zip(here, move))
                if any(a > b for a, b in zip(target, end)):
                    continue
                target_costs = state_by_coordinate[target]
                for state, value in current.items():
                    resulting, cost = advance(words, pairs, weights, scoring, here, state, move)
                    if value + cost < target_costs.get(resulting, inf):
                        target_costs[resulting] = value + cost
                        parent[target, resulting] = ((here, state), move)
        costs = state_by_coordinate[end]
    last_mode = min(costs, key=costs.__getitem__)
    state = (tuple(map(len, words)), last_mode)
    aligned = []
    while state != initial:
        state, move = parent[state]
        aligned.append(move)
    return costs[last_mode], tuple(reversed(aligned)), visited


def global_mincut(capacity):
    matrix = [row.copy() for row in capacity]
    active = list(range(len(matrix)))
    best = inf
    while len(active) > 1:
        waiting = set(active)
        connection = dict.fromkeys(active, 0)
        previous = None
        while waiting:
            chosen = max(waiting, key=connection.__getitem__)
            waiting.remove(chosen)
            if not waiting:
                best = min(best, connection[chosen])
                for v in active:
                    if v not in (previous, chosen):
                        matrix[previous][v] += matrix[chosen][v]
                        matrix[v][previous] = matrix[previous][v]
                active.remove(chosen)
            else:
                for v in waiting:
                    connection[v] += matrix[chosen][v]
                previous = chosen
    return best


def certify(words, pairs, weights, scoring, pieces, value):
    pair_tables = {pair: paired_tables(tuple(words[i] for i in pair), scoring) for pair in pairs}
    base = sum(weight * pair_tables[pair][0] for pair, weight in zip(pairs, weights))
    excluded = []
    anchor_boundaries = {p for a, b, forced in pieces if forced for p in (a, b)}
    for begin, end, forced in pieces:
        if begin == end:
            continue
        if forced:
            capacities = [[0] * len(words) for _ in words]
            for (i, j), weight in zip(pairs, weights):
                optimum, _, avoid_match = pair_tables[i, j]
                capacity = weight * (avoid_match[end[i], end[j]] - optimum) if weight else 0
                capacities[i][j] = capacities[j][i] = capacity
            excluded.append(global_mincut(capacities))
        elif end not in anchor_boundaries and end != tuple(map(len, words)):
            penalties = []
            for (i, j), weight in zip(pairs, weights):
                optimum, avoid_vertex, _ = pair_tables[i, j]
                avoid = avoid_vertex[end[i], end[j]]
                # Endpoints of a projected path cannot be avoided, even with weight zero.
                if avoid != inf:
                    penalties.append(weight * (avoid - optimum))
            excluded.append(min(penalties, default=inf))
    # The endpoints immediately before and after a forced all-row column
    # follow from the anchor itself. The presence of a redundant end check
    # is avoided by separately adding only genuine non-anchor boundaries.
    outside = base + min(excluded, default=inf)
    return {"pair_lower_bound": base,
            "outside_lower_bound": None if outside == inf else outside,
            "optimality_gap_bound": max(0, value - outside),
            "globally_optimal": value <= outside, "all_optima_respect_plan": value < outside}


def solve(words, scoring, *, weights=None, anchors=None, seed_length=3, limit=3, radius=1):
    if len(words) < 2 or seed_length < 1 or limit < 1 or radius < 0:
        raise ValueError("Require two rows, positive lengths for seeding and splitting, and nonnegative radius")
    if any("-" in word for word in words):
        raise ValueError("Input words must be ungapped")
    if len(scoring) != 3 or any(type(cost) is not int or cost < 0 for cost in scoring):
        raise ValueError("Scoring needs three nonnegative integer costs for mismatch, open, and extension")
    pairs = tuple(combinations(range(len(words)), 2))
    if weights is None:
        weights = (1,) * len(pairs)
    if len(weights) != len(pairs) or any(type(weight) is not int or weight < 0 for weight in weights):
        raise ValueError("Supply a nonnegative integer weight per pair in lexicographical order")
    if anchors is None:
        anchors = ordered_fragments(words, seed_length)
    pieces = zipper_plan(words, anchors, pairs, weights, scoring, limit, radius)
    optimum, path, visited = exact_tiles(words, pairs, weights, scoring, pieces)
    result = certify(words, pairs, weights, scoring, pieces, optimum)
    placed = [[] for _ in words]
    positions = [0] * len(words)
    for move in path:
        for row, bit in enumerate(move):
            placed[row].append(words[row][positions[row]] if bit else "-")
            positions[row] += bit
    result.update({"alignment": ["".join(row) for row in placed], "score": optimum,
                   "anchors": anchors, "tiles": len(pieces), "visited_states": visited})
    return result


def from_file(path):
    with Path(path).open() as file:
        data = load(file)
    anchors = data.get("anchors")
    if anchors is not None:
        anchors = tuple((tuple(record["begin"]), record["length"]) for record in anchors)
    return solve(data["words"], tuple(data["scoring"]), weights=data.get("weights"),
                 anchors=anchors, seed_length=data.get("seed_length", 3),
                 limit=data.get("limit", 3), radius=data.get("radius", 1))


def paths(lengths):
    allowed = moves(len(lengths))

    def visit(position, path):
        if position == lengths:
            yield path
            return
        for move in allowed:
            target = tuple(a + b for a, b in zip(position, move))
            if all(a <= b for a, b in zip(target, lengths)):
                yield from visit(target, path + (move,))

    yield from visit((0,) * len(lengths), ())


def positions_on(path, width):
    used = (0,) * width
    visited = {used}
    pairs_of_endpoints = set()
    for move in path:
        after = tuple(a + b for a, b in zip(used, move))
        visited.add(after)
        if all(move):
            pairs_of_endpoints.add(after)
        used = after
    return visited, pairs_of_endpoints


def direct_cost(words, choices, pairs, scoring, weights):
    rows = [[] for _ in words]
    used = [0] * len(words)
    for move in choices:
        for i, advance_i in enumerate(move):
            rows[i].append(words[i][used[i]] if advance_i else "-")
            used[i] += advance_i
    mismatch, opening, extension = scoring
    total = 0
    for (i, j), weight in zip(pairs, weights):
        symbols = [(a, b) for a, b in zip(rows[i], rows[j]) if (a, b) != ("-", "-")]
        for kind, run in groupby(symbols, key=lambda item: (item[0] == "-", item[1] == "-")):
            if any(kind):
                total += weight * (opening + extension * sum(1 for _ in run))
            else:
                total += weight * mismatch * sum(a != b for a, b in run)
    return total


def replay():
    checked_pairs = 0
    check_points = 0
    check_matches = 0
    words = tuple("".join(word) for size in range(3) for word in product("AB", repeat=size))
    for seqs in product(words, repeat=2):
        lengths = tuple(map(len, seqs))
        route_info = [(path, *positions_on(path, 2)) for path in paths(lengths)]
        for scoring in ((2, 0, 1), (5, 3, 1), (6, 1, 0), (0, 0, 0)):
            route_costs = [(direct_cost(seqs, path, ((0, 1),), scoring, (1,)), seen, matched)
                           for path, seen, matched in route_info]
            optimum, exclude_vertex, exclude_match = paired_tables(seqs, scoring)
            assert optimum == min(weight for weight, _, _ in route_costs)
            for point, avoided in exclude_vertex.items():
                assert avoided == min((cost for cost, seen, _ in route_costs if point not in seen),
                                      default=inf)
                check_points += 1
            for event, avoided in exclude_match.items():
                assert avoided == min((cost for cost, _, seen in route_costs if event not in seen),
                                      default=inf)
                check_matches += 1
            checked_pairs += 1
    random = Random(7228)
    checked_cuts = 0
    for size in range(2, 9):
        for _ in range(36):
            capacity = [[0] * size for _ in range(size)]
            for i, j in combinations(range(size), 2):
                capacity[i][j] = capacity[j][i] = random.randrange(9)
            expected = min(
                sum(capacity[i][j] for i, j in combinations(range(size), 2) if mask[i] != mask[j])
                for mask in product((False, True), repeat=size) if any(mask) and not all(mask)
            )
            assert global_mincut(capacity) == expected
            checked_cuts += 1
    checked_msas = checked_paths = certificate_strict = certificate_tied = 0
    pairs = tuple(combinations(range(3), 2))
    for _ in range(240):
        seqs = tuple(random.choice(words) for _ in range(3))
        lengths = tuple(map(len, seqs))
        scoring = 5, random.randrange(4), 1
        weights = tuple(random.randrange(3) for _ in pairs)
        anchors = ordered_fragments(seqs, 1) if random.randrange(2) else ()
        pieces = zipper_plan(seqs, anchors, pairs, weights, scoring, 1)
        separated, chosen, _ = exact_tiles(seqs, pairs, weights, scoring, pieces)
        assert direct_cost(seqs, chosen, pairs, scoring, weights) == separated
        report = certify(seqs, pairs, weights, scoring, pieces, separated)
        before = set()
        forced = set()
        for a, b, anchor in pieces:
            before.update((a, b))
            if anchor:
                forced.add(b)
        inside, outside = [], []
        for path in paths(lengths):
            seen, aligned = positions_on(path, 3)
            cost = direct_cost(seqs, path, pairs, scoring, weights)
            (inside if before <= seen and forced <= aligned else outside).append(cost)
            checked_paths += 1
        assert separated == min(inside)
        actual_outside = min(outside, default=inf)
        claimed = report["outside_lower_bound"] if report["outside_lower_bound"] is not None else inf
        assert claimed <= actual_outside
        assert separated - min(separated, actual_outside) <= report["optimality_gap_bound"]
        assert not report["globally_optimal"] or separated <= actual_outside
        assert not report["all_optima_respect_plan"] or separated < actual_outside
        checked_msas += 1
        certificate_strict += report["all_optima_respect_plan"]
        certificate_tied += report["globally_optimal"] and not report["all_optima_respect_plan"]

    example = ("PQABCRSXYZ", "PPQABCRSTXYZ", "PQABCRSTXYZ")
    seeded = solve(example, (5, 3, 1), seed_length=3, limit=2)
    unseeded = solve(example, (5, 3, 1), anchors=(), limit=2)
    reference = solve(example, (5, 3, 1), anchors=(), limit=max(map(len, example)))
    assert seeded["score"] == reference["score"]
    cross_cut = solve(("ABBA", "AA"), (9, 5, 1), anchors=(), limit=1, radius=0)
    assert cross_cut["score"] == 7 and cross_cut["alignment"] == ["ABBA", "A--A"]
    group_cut = solve(("A", "A", "A"), (9, 3, 1), seed_length=1)
    assert group_cut["pair_lower_bound"] == 0 and group_cut["outside_lower_bound"] == 16
    slack_example = solve(("XYZAABA", "XYZBABAA", "XYZAABB"), (4, 2, 1), limit=5)
    assert slack_example["score"] == 22 and slack_example["pair_lower_bound"] == 20
    assert slack_example["outside_lower_bound"] == 28 and slack_example["all_optima_respect_plan"]
    bad_fragment = solve(("AB", "BA"), (5, 1, 1), anchors=(((0, 0), 1),))
    assert bad_fragment["score"] == 9 and bad_fragment["outside_lower_bound"] == 4
    assert not bad_fragment["globally_optimal"] and bad_fragment["optimality_gap_bound"] == 5
    return {
        "pair_tables": checked_pairs, "pair_vertex_complements": check_points,
        "pair_match_complements": check_matches, "mincut_enumerations": checked_cuts,
        "msa_fixtures": checked_msas, "enumerated_msa_paths": checked_paths,
        "strict_certificates": certificate_strict, "weak_equality_certificates": certificate_tied,
        "cross_cut_gap": cross_cut,
        "strict_certificate_above_pair_bound": slack_example,
        "uncertified_fragment": bad_fragment,
        "three_row_mincut_bound": group_cut["outside_lower_bound"],
        "example": {label: {field: result[field] for field in
                            ("score", "visited_states", "globally_optimal", "outside_lower_bound")}
                    for label, result in (("seeded", seeded), ("unseeded", unseeded), ("full", reference))},
    }


if __name__ == "__main__":
    print(dumps(from_file(argv[1]) if len(argv) > 1 else replay(), indent=2))
