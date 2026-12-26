"""Validate each returned network and compare the chain search to a brute oracle."""
from itertools import combinations
import json
from random import Random

from construct import column_supports, decomposed_network, direct_network, longest_chain, solve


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


def check(rows, width):
    strings = [binary(x, width) for x in rows]
    result = solve(strings)
    assert 0 <= result["lower_bound"] <= result["upper_bound"]
    assert result["upper_bound"] == min(result["global_spine_bound"], result["component_spine_bound"])
    direct = direct_network(rows)
    split, pieces = decomposed_network(rows, column_supports(rows, width))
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
    for width in range(5):
        space = 1 << width
        for mask in range(1 << (space - 1)):
            rows = [0] + [h for h in range(1, space) if mask & (1 << (h - 1))]
            check(rows, width)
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
        "brute_longest_chain_comparisons": oracle,
        "random_trials_each_with_column_permutation": random_trials,
        "full_cube_fixtures": 7,
        "independent_conflict_block_fixtures": 64,
        "nested_and_repeated_fixtures": 2,
        "invalid_inputs": 4,
    }, indent=2))


if __name__ == "__main__":
    main()
