"""Validate each returned network and compare the chain search to a brute oracle."""
from itertools import combinations
import json
from random import Random

from construct import column_supports, decomposed_network, direct_network, longest_chain, scheduled_network, solve


def binary(x, d):
    return format(x, f"0{d}b") if d else ""


def verify_network(states, parents, taxa, rows, width, bound):
    children = [[] for _ in states]
    assert states[0] == 0 and parents[0] == ()
    reticulations = 0
    origin = [None] * width
    matched = set()
    for i, inputs in enumerate(parents):
        assert 0 <= states[i] < 1 << width
        if i:
            assert len(inputs) in (1, 2)
        for j in inputs:
            assert 0 <= j < i
            children[j].append(i)
        if len(inputs) == 1:
            previous = states[inputs[0]]
            assert states[i] & previous == previous
            added = states[i] ^ previous
            for j in range(width):
                if added & (1 << j):
                    assert origin[j] is None
                    origin[j] = i
        if len(inputs) == 2:
            first, second = (states[j] for j in inputs)
            assert inputs[0] != inputs[1]
            assert states[i] & (first | second) == states[i]
            assert states[i] & (first & second) == (first & second)
            reticulations += 1

    for i, taxon in enumerate(taxa):
        if taxon is None:
            assert children[i]
        else:
            assert not children[i] and taxon not in matched
            assert states[i] == rows[taxon]
            matched.add(taxon)
        if len(parents[i]) == 2:
            assert len(children[i]) == 1
    assert matched == set(range(len(rows))) and reticulations == bound

    for j in range(width):
        want = {i for i, state in enumerate(states) if state & (1 << j)}
        inverse = set(range(len(states))) - want
        for nodes, start in ((want, origin[j]), (inverse, 0)):
            reached = set()
            stack = [] if start is None else [start]
            while stack:
                i = stack.pop()
                assert i in nodes
                if i not in reached:
                    reached.add(i)
                    stack.extend(k for k in children[i] if k in nodes)
            assert reached == nodes


def assert_network(network, rows, width):
    assert_network_values = [[v.state, v.parents, v.taxon] for v in network.vertices]
    states, parents, taxa = zip(*assert_network_values)
    verify_network(states, parents, taxa, rows, width, network.reticulations)


def exact_costs(width):
    """Minimum costs for covering every subset of the small profile cube."""
    space = 1 << width
    infinity = space + 1
    dist = [infinity] * (1 << space)
    dist[1] = 0
    mixtures = [[sum(1 << z for z in range(space)
                     if (a & b) & ~z == 0 and z & ~(a | b) == 0)
                 for b in range(space)] for a in range(space)]
    for state in range(1, len(dist), 2):
        if dist[state] == infinity:
            continue
        rows = [x for x in range(space) if state >> x & 1]
        active = 0
        mixed = 0
        for i, x in enumerate(rows):
            active |= x
            for y in rows[:i]:
                mixed |= mixtures[x][y]
        for z in range(space):
            target = state | (1 << z)
            if z & active in rows:
                dist[target] = min(dist[target], dist[state])
            elif mixed >> z & 1:
                dist[target] = min(dist[target], dist[state] + 1)
    for x in range(space):
        for state in range(1, len(dist), 2):
            dist[state] = min(dist[state], dist[state | (1 << x)])
    return dist


def check_packing(witness, supports):
    for a, b in witness:
        assert a in supports and b in supports
        assert a & b and a & ~b and b & ~a
    for (a, b), (c, d) in combinations(witness, 2):
        # Explicitly compare projections of labels rather than support containment.
        def uniform(union, first, second):
            return len({(first >> i & 1, second >> i & 1) for i in range(union.bit_length())
                        if union >> i & 1}) == 1
        assert uniform(a | b, c, d) or uniform(c | d, a, b)


def check(rows, width):
    strings = [binary(x, width) for x in rows]
    result = solve(strings)
    assert 0 <= result["lower_bound"] <= result["upper_bound"]
    spine_bound = min(result["global_spine_bound"], result["component_spine_bound"])
    assert result["upper_bound"] == min(spine_bound, result["schedule_cost"])
    states, parents, taxa = zip(*[(int(v["state"] or "0", 2), tuple(v["parents"]), v["taxon"])
                                 for v in result["vertices"]])
    verify_network(states, parents, taxa, rows, width, result["upper_bound"])
    direct = direct_network(rows)
    split, pieces = decomposed_network(rows, column_supports(rows, width))
    masks = column_supports(rows, width)
    check_packing(result["packing"], masks)
    peel, rounds, work = scheduled_network(rows, masks)
    assert_network(peel, rows, width)
    assert peel.reticulations == result["schedule_cost"] <= work == result["schedule_allowance"]
    lower, upper = result["lower_bound"], result["upper_bound"]
    assert result["rounds"] == rounds <= lower
    assert 2 * work + 3 * rounds**2 <= (18 * lower + 3) * rounds
    assert 2 * upper**2 <= spine_bound * lower * (15 * lower + 3)
    assert upper**2 <= 9 * spine_bound * lower**2
    assert upper <= sum(c.column_count for c in pieces) + lower
    size = max((c.column_count for c in pieces), default=0)
    assert upper <= (size + 1) * lower
    assert spine_bound <= max(0, (1 << size) - 2) * result["basic_lower_bound"]
    assert_network(direct, rows, width)
    assert_network(split, rows, width)
    assert direct.reticulations == result["global_spine_bound"]
    assert split.reticulations == result["component_spine_bound"]
    assert len(pieces) == result["conflict_components"]
    assert direct.reticulations == len(set(rows)) - len(longest_chain(set(rows)))
    if pieces:
        assert split.reticulations <= len(pieces) * max(len(piece.fibres) - 1 for piece in pieces)
    else:
        assert split.reticulations == 0
    return result


def brute_chain(data):
    present = sorted(data, key=int.bit_count)
    return max(
        n for n in range(1, len(present) + 1)
        if any(all(a & b == a for a, b in zip(seq, seq[1:]))
               for seq in combinations(present, n))
    )


def main():
    exhaustive = 0
    oracle = 0
    tight = 0
    improved = 0
    for width in range(5):
        opt = exact_costs(width)
        space = 1 << width
        for mask in range(1 << (space - 1)):
            rows = [0] + [h for h in range(1, space) if mask & (1 << (h - 1))]
            result = check(rows, width)
            optimum = opt[2 * mask + 1]
            assert result["lower_bound"] <= optimum <= result["upper_bound"]
            tight += int(result["lower_bound"] == result["upper_bound"])
            improved += int(result["lower_bound"] > result["basic_lower_bound"])
            exhaustive += 1
            if width < 4 or mask % 101 == 0:
                assert len(longest_chain(set(rows))) == brute_chain(rows)
                oracle += 1

    rng = Random(200101)
    random_trials = 300
    for _ in range(random_trials):
        width = rng.randint(0, 16)
        rows = [0] + [rng.randrange(1 << width) for _ in range(rng.randint(1, 26))]
        rng.shuffle(rows)
        result = check(rows, width)
        column_order = rng.sample(range(width), width)
        shifted = [sum((1 << j) for j, k in enumerate(column_order) if row & (1 << k)) for row in rows]
        assert check(shifted, width)["upper_bound"] == result["upper_bound"]

    # Histories with known recombination budgets, including long paths and reused donors.
    histories = 180
    for _ in range(histories):
        width = rng.randint(6, 45)
        budget = rng.randint(1, 8)
        states = [0, 1]
        events = list(range(1, width)) + [None] * budget
        rng.shuffle(events)
        for event in events:
            if event is None:
                a, b = rng.sample(states, 2)
                select = rng.getrandbits(width)
                states.append((a & select) | (b & ~select))
            else:
                states.append(rng.choice(states) | (1 << event))
        rows = [0] + [p for p in states[1:] if rng.random() < 0.8]
        result = check(rows, width)
        assert result["lower_bound"] <= budget
        r = result["rounds"]
        assert 2 * result["schedule_allowance"] + 3 * r**2 <= (18 * budget + 3) * r

    # A chain nested inside a fibre of a separate nontrivial conflict component.
    nested = [0b00000, 0b10000, 0b01000, 0b11000, 0b11010, 0b11001, 0b11011, 0b11101]
    check(nested, 5)

    for width in range(2, 9):
        result = check(list(range(1 << width)), width)
        assert result["lower_bound"] == result["upper_bound"] == (1 << width) - width - 1

    for pieces in range(1, 65):
        rows = [0] + [code << (2 * i) for i in range(pieces) for code in (1, 2, 3)]
        result = check(rows, 2 * pieces)
        assert result["lower_bound"] == result["upper_bound"] == pieces
        assert result["global_spine_bound"] == 3 * pieces - 2

    # Two incompatible mutation chains whose terminal union is a single recombination.
    for length in (2, 5, 12, 30, 64):
        half = [(1 << j) - 1 for j in range(1, length + 1)]
        rows = [0] + half + [x << length for x in half] + [(1 << (2 * length)) - 1]
        result = check(rows, 2 * length)
        assert result["rounds"] == result["lower_bound"] == 1
        assert result["component_spine_bound"] == result["global_spine_bound"] == length
        assert result["schedule_cost"] <= 3
        assert result["upper_bound"] == min(3, length)

    # A bridge site connects otherwise separated conflicts.
    bridge = check([0, 2, 3, 8, 12, 17, 20], 5)
    assert bridge["basic_lower_bound"] == 1 < len(bridge["packing"]) == 2

    # Dense components have many local profiles, even when isolated sites mask the global bound.
    cubes = [0] + [code << (3*i) for i in range(2) for code in range(1, 8)]
    isolated = [row + ((1 << (5+i)) if i else 0) for i, row in enumerate(cubes)]
    joint = check(isolated, 20)
    assert joint["basic_lower_bound"] == 4 < joint["aggregate_lower_bound"] == 7

    paired = check([0, 31, 24, 25, 19, 2, 23], 5)
    assert paired["basic_lower_bound"] == 1 < paired["rounds"] == paired["upper_bound"] == 2

    # Repeated observed rows, repeated character columns and a constant zero column.
    repeated = ["00000", "11000", "00110", "11110", "11110", "00000"]
    result = check([int(row, 2) for row in repeated], 5)
    assert result["lower_bound"] == result["upper_bound"] == 1

    for invalid in ([], ["01"], ["0", "11"], ["0", "2"]):
        try:
            solve(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    print(json.dumps({
        "exhaustive_binary_datasets": exhaustive,
        "tight_certificates_on_small_cubes": tight,
        "improved_lower_bound_on_small_cubes": improved,
        "brute_longest_chain_comparisons": oracle,
        "random_trials_each_with_column_permutation": random_trials,
        "random_histories_with_known_budgets": histories,
        "full_cube_fixtures": 7,
        "independent_conflict_block_fixtures": 64,
        "nested_and_repeated_fixtures": 2,
        "incompatible_chain_lengths": [2, 5, 12, 30, 64],
        "bridge_packing": len(bridge["packing"]),
        "dense_aggregate_bound": joint["aggregate_lower_bound"],
        "paired_rounds": paired["rounds"],
        "invalid_inputs": 4,
    }, indent=2))


if __name__ == "__main__":
    main()
