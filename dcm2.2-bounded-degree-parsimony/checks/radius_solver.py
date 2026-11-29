#!/usr/bin/env python3
"""Exact optimizer for the universal degree-four cherry caterpillar.

Input JSON: {"variables": n, "characters": ["001011", ...]}.
Each binary string lists L, then A_v0,A_v1,B_v0,B_v1 for v=0,...,n-1,
then R. The common background is 0 + 0101*n + 1.

The solver accepts the stronger verified promise of at most one active
variable per character: a variable is active when both its cherries are
homogeneous. Every radius-three character satisfies this promise. All
characters have unit weight; repeated strings implement integer weights.

The proof is OPR/Radius.lean. This independent Python implementation uses
O((n+1)*(m+1)) time and O((n+1)*m+n) storage including its parsed matrix;
the cost buckets use O(n) space. Run --self-test against a separate Sankoff
dynamic program on literal resolved trees.
"""

import argparse
import itertools
import json
import random
import sys
from pathlib import Path


MODE_NAMES = ("positive", "negative", "neutral")


def merge(left, right):
    cost_left, states_left = left
    cost_right, states_right = right
    intersection = states_left & states_right
    return (cost_left + cost_right + (not intersection),
            intersection or (states_left | states_right))


def character_score(bits, modes):
    """Linear Fitch evaluation of one actual resolved caterpillar."""
    message = (0, 1 << bits[-1])
    for variable in reversed(range(len(modes))):
        offset = 1 + 4 * variable
        first = merge((0, 1 << bits[offset]), (0, 1 << bits[offset + 1]))
        second = merge((0, 1 << bits[offset + 2]), (0, 1 << bits[offset + 3]))
        mode = modes[variable]
        if mode == 0:
            message = merge(first, merge(second, message))
        elif mode == 1:
            message = merge(second, merge(first, message))
        else:
            message = merge(merge(first, second), message)
    return merge((0, 1 << bits[0]), message)[0]


def validate(variable_count, characters):
    if type(variable_count) is not int or variable_count < 0:
        raise ValueError('"variables" must be a nonnegative integer')
    if not isinstance(characters, list):
        raise ValueError('"characters" must be a list of binary strings')
    width = 4 * variable_count + 2
    background = "0" + "0101" * variable_count + "1"
    parsed, owners, radii = [], [], []
    for index, character in enumerate(characters):
        if not isinstance(character, str) or len(character) != width or set(character) - {"0", "1"}:
            raise ValueError(f"character {index} must contain exactly {width} binary digits")
        bits = tuple(map(int, character))
        active = [v for v in range(variable_count)
                  if bits[4*v+1] == bits[4*v+2] and bits[4*v+3] == bits[4*v+4]]
        if len(active) > 1:
            raise ValueError(f"character {index} has {len(active)} active variables; "
                             "the verified unary promise is not satisfied")
        parsed.append(bits)
        owners.append(active[0] if active else None)
        radii.append(sum(a != b for a, b in zip(character, background)))
    return parsed, owners, radii


def solve(variable_count, characters):
    parsed, owners, radii = validate(variable_count, characters)
    buckets = [[0, 0, 0] for _ in range(variable_count)]
    uniform_modes = [[mode] * variable_count for mode in range(3)]
    constant = 0
    for bits, owner in zip(parsed, owners):
        if owner is None:
            constant += character_score(bits, uniform_modes[2])
        else:
            for mode in range(3):
                buckets[owner][mode] += character_score(bits, uniform_modes[mode])
    # Match Lean's bestMode: positive, then negative, then neutral wins ties.
    modes = [min(range(3), key=lambda mode: costs[mode]) for costs in buckets]
    optimum = constant + sum(costs[mode] for costs, mode in zip(buckets, modes))
    site_scores = [character_score(bits, modes) for bits in parsed]
    assert sum(site_scores) == optimum
    return {
        "minimum_score": optimum,
        "modes": modes,
        "mode_names": [MODE_NAMES[mode] for mode in modes],
        "site_scores": site_scores,
        "constant_cost": constant,
        "bucket_costs_positive_negative_neutral": buckets,
        "active_variable_by_site": owners,
        "hamming_distances": radii,
        "radius_three_promise": all(radius <= 3 for radius in radii),
        "verified_scope": "at_most_one_active_variable_per_character",
    }


def literal_tree(modes):
    """Postorder adjacency representation; a leaf is ('leaf', input_index)."""
    nodes = []

    def leaf(index):
        nodes.append(("leaf", index))
        return len(nodes) - 1

    def fork(left, right):
        nodes.append(("fork", left, right))
        return len(nodes) - 1

    continuation = leaf(4 * len(modes) + 1)
    for variable in reversed(range(len(modes))):
        first = fork(leaf(4*variable+1), leaf(4*variable+2))
        second = fork(leaf(4*variable+3), leaf(4*variable+4))
        mode = modes[variable]
        if mode == 0:
            continuation = fork(first, fork(second, continuation))
        elif mode == 1:
            continuation = fork(second, fork(first, continuation))
        else:
            continuation = fork(fork(first, second), continuation)
    fork(leaf(0), continuation)
    return nodes


def sankoff(nodes, bits, witness=False):
    """Independent state-cost DP. No Fitch states or merge calls are used."""
    infinity = len(nodes) + 1
    costs = []
    for node in nodes:
        if node[0] == "leaf":
            costs.append(tuple(0 if state == bits[node[1]] else infinity for state in (0, 1)))
        else:
            costs.append(tuple(sum(min(costs[child][other] + (state != other)
                                       for other in (0, 1)) for child in node[1:])
                               for state in (0, 1)))
    optimum = min(costs[-1])
    if not witness:
        return optimum
    states = [None] * len(nodes)
    states[-1] = min((0, 1), key=lambda state: costs[-1][state])
    for index in reversed(range(len(nodes))):
        node = nodes[index]
        if node[0] == "fork":
            for child in node[1:]:
                states[child] = min((0, 1), key=lambda state: costs[child][state] + (state != states[index]))
    changed = sum(states[index] != states[child]
                  for index, node in enumerate(nodes) if node[0] == "fork" for child in node[1:])
    assert changed == optimum
    assert all(states[index] == bits[node[1]] for index, node in enumerate(nodes) if node[0] == "leaf")
    return {"score": optimum, "state_by_node": states}


def self_test():
    checked_characters = checked_modes = checked_profiles = 0
    rng = random.Random(20261129)
    for n in range(4):
        mode_vectors = list(itertools.product(range(3), repeat=n))
        trees = [literal_tree(modes) for modes in mode_vectors]
        background = tuple(map(int, "0" + "0101" * n + "1"))
        if n <= 2:
            candidates = itertools.product(range(2), repeat=4*n+2)
        else:
            candidates = []
            for radius in range(4):
                for positions in itertools.combinations(range(4*n+2), radius):
                    bits = list(background)
                    for position in positions:
                        bits[position] ^= 1
                    candidates.append(tuple(bits))
        accepted = []
        for bits in candidates:
            character = "".join(map(str, bits))
            try:
                result = solve(n, [character])
            except ValueError:
                continue
            values = [sankoff(tree, bits) for tree in trees]
            assert result["minimum_score"] == min(values), (n, character, result, values)
            for modes, value in zip(mode_vectors, values):
                assert character_score(bits, modes) == value
            assert sankoff(literal_tree(result["modes"]), bits, True)["score"] == min(values)
            accepted.append(character)
            checked_characters += 1
            checked_modes += len(mode_vectors)
        for _ in range(30):
            profile = rng.choices(accepted, k=rng.randrange(0, 13))
            result = solve(n, profile)
            expected = min(sum(sankoff(tree, tuple(map(int, site))) for site in profile) for tree in trees)
            assert result["minimum_score"] == expected, (n, profile, result, expected)
            checked_profiles += 1
    try:
        solve(2, ["0001100111"])
    except ValueError:
        pass
    else:
        raise AssertionError("an out-of-promise character was accepted")
    print(f"PASS: {checked_characters} characters, {checked_modes} refinement scores, "
          f"{checked_profiles} profiles, ancestral witnesses, and promise rejection.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", help="JSON file; omitted means stdin")
    parser.add_argument("--output", help="write JSON here instead of stdout")
    parser.add_argument("--witnesses", action="store_true", help="include the resolved tree and optimal ancestral states")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    try:
        data = json.loads(Path(args.input).read_text() if args.input else sys.stdin.read())
        result = solve(data["variables"], data["characters"])
        if args.witnesses:
            nodes = literal_tree(result["modes"])
            result["tree_nodes_postorder"] = nodes
            result["ancestral_witnesses"] = [sankoff(nodes, tuple(map(int, site)), True) for site in data["characters"]]
        output = json.dumps(result, indent=2) + "\n"
        if args.output:
            Path(args.output).write_text(output)
        else:
            sys.stdout.write(output)
    except (ValueError, KeyError, TypeError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
