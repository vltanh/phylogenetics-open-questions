"""Certify matches of independently aligned queries against a fixed profile."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Mapping, Sequence

Number = int | Fraction
MATCH, INSERT, DELETE = range(3)
START = (0, 0, MATCH)


@dataclass(frozen=True)
class Placement:
    targets: tuple[int | None, ...]
    score: Number
    gaps: Number


@dataclass(frozen=True)
class Certificate:
    placement: Placement
    regret: dict[int, Number]
    kept: dict[int, int]


def vertices(n, m):
    return product(range(n + 1), range(m + 1), range(3))


def outgoing(node, n, m, opening, extension):
    """Yield destination, gap contribution, query consumption, and its target."""
    i, j, last = node
    if i < n and j < m:
        yield (i + 1, j + 1, MATCH), 0, True, j
    if i < n:
        yield (i + 1, j, INSERT), -(extension if last == INSERT else opening), True, None
    if j < m:
        yield (i, j + 1, DELETE), -(extension if last == DELETE else opening), False, None


def best_placement(query, profile, opening, extension):
    n, m = len(query), len(profile)
    scores = {START: 0}
    parents = {}
    for node in vertices(n, m):
        if node not in scores:
            continue
        for target, gap, _, column in outgoing(node, n, m, opening, extension):
            value = scores[node] + gap
            if column is not None:
                value += profile[column][query[node[0]]]
            if target not in scores or value > scores[target]:
                scores[target] = value
                parents[target] = node, gap, column
    endpoints = ((n, m, last) for last in range(3))
    end = max((node for node in endpoints if node in scores), key=scores.__getitem__)
    score = scores[end]
    targets = []
    gaps = 0
    while end != START:
        previous, gap, column = parents[end]
        if previous[0] != end[0]:
            targets.append(column)
        gaps += gap
        end = previous
    return Placement(tuple(reversed(targets)), score, gaps)


def replacement_weights(query, profile, reference, alphabet):
    """Return (uncorrected, best actual single-letter correction) score deltas."""
    choices = [*profile, dict.fromkeys(alphabet, 0)]
    deltas = []
    for observed, old_target in zip(query, reference.targets):
        old = choices[len(profile) if old_target is None else old_target]
        row = {}
        for column, values in enumerate(choices):
            actual = values[observed] - old[observed]
            amended = [values[letter] - old[letter] for letter in alphabet if letter != observed]
            row[None if column == len(profile) else column] = (
                (0, actual), (1, max(amended))
            ) if amended else ((0, actual),)
        deltas.append(row)
    return deltas


def certify(
    query: str,
    profile: Sequence[Mapping[str, Number]],
    alphabet: Sequence[str],
    radius: int,
    opening: Number,
    extension: Number,
    reject: Number = 0,
) -> Certificate:
    """Compute exact worst omitted-anchor advantage over the nominal best placement."""
    if radius < 0 or opening < 0 or extension < 0 or not alphabet:
        raise ValueError("require a nonnegative radius and gap costs and a nonempty alphabet")
    if set(query).difference(alphabet) or any(set(alphabet).difference(column) for column in profile):
        raise ValueError("query and profile must use the stated alphabet")
    n, m = len(query), len(profile)
    budget = min(radius, n)
    reference = best_placement(query, profile, opening, extension)
    if not any(column is not None for column in reference.targets):
        return Certificate(reference, {}, {})
    deltas = replacement_weights(query, profile, reference, alphabet)
    order = list(vertices(n, m))
    forward = {node: [None] * (budget + 1) for node in order}
    backward = {node: [None] * (budget + 1) for node in order}

    forward[START] = [0] * (budget + 1)
    for node in order:
        i = node[0]
        for target, gap, consumes, column in outgoing(node, n, m, opening, extension):
            weights = deltas[i][column] if consumes else ((0, 0),)
            for change, delta in weights:
                for limit in range(change, budget + 1):
                    value = forward[node][limit - change]
                    if value is not None:
                        candidate = value + gap + delta
                        best = forward[target][limit]
                        if best is None or candidate > best:
                            forward[target][limit] = candidate

    for last in range(3):
        backward[n, m, last] = [0] * (budget + 1)
    for node in reversed(order):
        i = node[0]
        for target, gap, consumes, column in outgoing(node, n, m, opening, extension):
            weights = deltas[i][column] if consumes else ((0, 0),)
            for change, delta in weights:
                for limit in range(change, budget + 1):
                    value = backward[target][limit - change]
                    if value is not None:
                        candidate = value + gap + delta
                        best = backward[node][limit]
                        if best is None or candidate > best:
                            backward[node][limit] = candidate

    losses = sorted(
        (profile[column][query[i]] - min(profile[column][letter] for letter in alphabet)
         for i, column in enumerate(reference.targets) if column is not None),
        reverse=True,
    )
    reject_regret = reject - reference.score + sum(losses[:budget])
    regret = {i: reject_regret for i, column in enumerate(reference.targets) if column is not None}
    for node in order:
        i = node[0]
        if i not in regret:
            continue
        for target, gap, consumes, column in outgoing(node, n, m, opening, extension):
            if not consumes or column == reference.targets[i]:
                continue
            for change, delta in deltas[i][column]:
                for left_limit in range(budget - change + 1):
                    before = forward[node][left_limit]
                    after = backward[target][budget - change - left_limit]
                    if before is not None and after is not None:
                        regret[i] = max(regret[i], before + gap + delta + after - reference.gaps)
    kept = {i: reference.targets[i] for i in regret if regret[i] < 0}
    return Certificate(reference, regret, kept)


def render(backbone, queries, kept):
    """Preserve all backbone columns and make uncertified query residues private."""
    if not backbone:
        raise ValueError("backbone must contain at least one row")
    width = len(backbone[0])
    if any(len(row) != width for row in backbone) or len(queries) != len(kept):
        raise ValueError("incompatible backbone or query dimensions")
    if any("-" in row for row in queries):
        raise ValueError("query rows must be ungapped")
    shared = [list(row) for row in backbone] + [["-"] * width for _ in queries]
    private = [[] for _ in range(width + 1)]
    for index, (query, anchors) in enumerate(zip(queries, kept)):
        owner = len(backbone) + index
        previous_residue, previous_column = -1, -1
        for residue, column in sorted(anchors.items()):
            if not (previous_residue < residue < len(query) and previous_column < column < width):
                raise ValueError("anchors must be ordered and in range")
            private[column].extend((owner, letter) for letter in query[previous_residue + 1:residue])
            shared[owner][column] = query[residue]
            previous_residue, previous_column = residue, column
        private[width].extend((owner, letter) for letter in query[previous_residue + 1:])
    output = [[] for _ in shared]
    for column, insertions in enumerate(private):
        for owner, letter in insertions:
            for row, letters in enumerate(output):
                letters.append(letter if row == owner else "-")
        if column < width:
            for letters, row in zip(output, shared):
                letters.append(row[column])
    return ["".join(row) for row in output]
