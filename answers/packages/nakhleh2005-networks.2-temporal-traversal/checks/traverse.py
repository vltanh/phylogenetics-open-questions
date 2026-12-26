"""Deterministic tier-preserving rNNI* routing and stackless enumeration.

A family is a sorted tuple of cluster bit masks. A chain is a tuple of
families in decreasing width. The reference implementation takes valid
chains on singleton families or valid suffixes as input.
"""

from collections import defaultdict, deque
from itertools import combinations

TREE = 0
RETICULATION = 1


def singletons(size):
    return tuple(1 << i for i in range(size))


def successors(family):
    clusters = set(family)
    moves = {}
    for a, b in combinations(family, 2):
        endpoint = tuple(sorted(clusters - {a, b} | {a | b}))
        moves[endpoint] = TREE
    for triple in combinations(family, 3):
        for b in triple:
            a, c = (arm for arm in triple if arm != b)
            endpoint = tuple(sorted(clusters - set(triple) | {a | b, b | c}))
            moves[endpoint] = RETICULATION
    return moves


def feasible(width, remaining):
    return 0 <= remaining <= max(0, width - 2)


def some_completion(start, remaining):
    if not feasible(len(start), remaining):
        raise ValueError("infeasible reticulation count")
    chain = [start]
    while len(chain[-1]) > 1:
        kind = RETICULATION if remaining else TREE
        options = successors(chain[-1])
        chain.append(min(end for end, event in options.items() if event == kind))
        remaining -= kind
    return tuple(chain)


def reticulations(chain):
    return sum(successors(a)[b] for a, b in zip(chain, chain[1:]))


def bridge_exits(family, desired_count, target_first):
    """Map each other feasible first step to a deterministic exit witness."""
    by_witness = defaultdict(list)
    by_first = defaultdict(list)
    for first, first_kind in successors(family).items():
        for end, second_kind in successors(first).items():
            cost = first_kind + second_kind
            if feasible(len(end), desired_count - cost):
                witness = (end, cost)
                by_witness[witness].append(first)
                by_first[first].append(witness)

    todo = deque([target_first])
    found = {target_first}
    visited_witnesses = set()
    exits = {}
    while todo:
        toward_target = todo.popleft()
        for witness in sorted(by_first[toward_target]):
            if witness in visited_witnesses:
                continue
            visited_witnesses.add(witness)
            end, cost = witness
            for other_first in sorted(by_witness[witness]):
                if other_first in found:
                    continue
                found.add(other_first)
                exits[other_first] = (toward_target, end, cost)
                todo.append(other_first)
    return exits


def next_move(chain, target, count):
    """Return the next chain, or None at the target."""
    if chain == target:
        return None
    family, first = chain[:2]
    target_first = target[1]
    first_cost = successors(family)[first]
    if first == target_first:
        step = next_move(chain[1:], target[1:], count - first_cost)
        return (family,) + step

    toward_target, end, cost = bridge_exits(family, count, target_first)[first]
    common = some_completion(end, count - cost)
    exit_chain = (family, first) + common
    if chain == exit_chain:
        return (family, toward_target) + common
    step = next_move(chain[1:], exit_chain[1:], count - first_cost)
    return (family,) + step


def neighbors(chain):
    """Generate all tier-preserving rNNI* neighbors."""
    for rank in range(1, len(chain) - 1):
        previous, current, following = chain[rank - 1:rank + 2]
        options = successors(previous)
        count = options[current] + successors(current)[following]
        for replacement, event in options.items():
            if replacement == current:
                continue
            next_event = successors(replacement).get(following)
            if next_event is not None and event + next_event == count:
                yield chain[:rank] + (replacement,) + chain[rank + 1:]


def reverse_walk(target, count):
    """Yield ('move', chain) on traversal and ('output', chain) on emission."""
    current = target
    even_depth = True
    yield "output", target
    after = None
    while True:
        child = next((candidate for candidate in sorted(neighbors(current))
                      if (after is None or candidate > after)
                      and next_move(candidate, target, count) == current), None)
        if child is not None:
            current = child
            after = None
            even_depth = not even_depth
            yield "move", current
            if even_depth:
                yield "output", current
            continue

        if current == target:
            return
        if not even_depth:
            yield "output", current
        after = current
        current = next_move(current, target, count)
        even_depth = not even_depth
        yield "move", current
