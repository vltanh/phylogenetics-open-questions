"""Signed block operations and the independent-cost strip algorithm."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations


def invert(word):
    return tuple(-entry for entry in reversed(word))


@dataclass(frozen=True)
class Move:
    kind: str
    a: int
    b: int
    c: int = 0


def apply(word, move):
    a, b, c = move.a, move.b, move.c
    if move.kind == "R":
        return word[:a] + invert(word[a:b]) + word[b:]
    left, right = word[a:b], word[b:c]
    if move.kind == "T":
        swapped = right + left
    elif move.kind == "I-left":
        swapped = right + invert(left)
    elif move.kind == "I-right":
        swapped = invert(right) + left
    elif move.kind == "revrev":
        swapped = invert(left) + invert(right)
    else:
        raise ValueError("unknown move")
    return word[:a] + swapped + word[c:]


def inversions_for(move):
    """Replace a transposition or inverted transposition by reversals."""
    a, b, c = move.a, move.b, move.c
    if move.kind == "R":
        return (move,)
    if move.kind == "T":
        return (Move("R", a, b), Move("R", b, c), Move("R", a, c))
    if move.kind == "I-left":
        return (Move("R", b, c), Move("R", a, c))
    if move.kind == "I-right":
        return (Move("R", a, b), Move("R", a, c))
    raise ValueError("expected a three-operation move")


def three_block_table():
    """Shortest inverted-transposition words on three oriented abstract blocks."""
    identity = (1, 2, 3)
    paths = {identity: ()}
    queue = deque([identity])
    generators = tuple(Move(kind, a, b, c) for a, b, c in combinations(range(4), 3)
                       for kind in ("I-left", "I-right"))
    while queue:
        before = queue.popleft()
        for move in generators:
            after = apply(before, move)
            if after not in paths:
                paths[after] = paths[before] + (move,)
                queue.append(after)
    return paths


def breakpoints(word):
    bracketed = (0,) + word + (len(word) + 1,)
    return sum(b != a + 1 for a, b in zip(bracketed, bracketed[1:]))


def strips(word):
    runs = []
    for x in word:
        if runs and x == runs[-1][-1] + 1:
            runs[-1].append(x)
        else:
            runs.append([x])
    return [tuple(run) for run in runs]


def strip_order(word, reversal_cost, inverted_cost):
    """Sort with cheap transpositions, using at most two sign-changing moves."""
    word = tuple(word)
    if {abs(x) for x in word} != set(range(1, len(word) + 1)):
        raise ValueError("expected a signed permutation")
    if len(word) < 2:
        return [Move("R", 0, 1)] if word == (-1,) else []

    blocks = strips(word)
    if all(block[0] < 0 for block in blocks) and len(blocks) == 1 and inverted_cost < reversal_cost:
        block, = blocks
        blocks = [block[:1], block[1:]]
    moves = []

    def label(block):
        return min(map(abs, block))

    def record(kind, a, b, c=0):
        offsets = [0]
        for block in blocks:
            offsets.append(offsets[-1] + len(block))
        moves.append(Move(kind, offsets[a], offsets[b], offsets[c]))
        if kind == "R":
            blocks[a:b] = [invert(block) for block in reversed(blocks[a:b])]
        elif kind == "I-left":
            blocks[a:c] = blocks[b:c] + [invert(block) for block in reversed(blocks[a:b])]
        else:
            blocks[a:c] = blocks[b:c] + blocks[a:b]

    def move_before(key, slot):
        current = next(j for j, block in enumerate(blocks) if label(block) == key)
        if slot < current:
            record("T", slot, current, current + 1)
        elif slot > current + 1:
            record("T", current, current + 1, slot)

    negative = sorted(label(block) for block in blocks if block[0] < 0)
    positive = sorted(label(block) for block in blocks if block[0] > 0)
    if not positive and inverted_cost < reversal_cost:
        middle = len(blocks) // 2
        order = list(reversed(negative[:middle])) + list(reversed(negative[middle:]))
        for slot, key in enumerate(order):
            move_before(key, slot)
        record("I-left", 0, middle, len(blocks))
        record("I-left", 0, len(blocks) - middle, len(blocks))
    else:
        for slot, key in enumerate(reversed(negative)):
            move_before(key, slot)
        if negative:
            if reversal_cost <= inverted_cost:
                record("R", 0, len(negative))
            else:
                record("I-left", 0, len(negative), len(negative) + 1)
        fixed = set(negative)
        for key in positive:
            slot = next((j for j, block in enumerate(blocks)
                         if label(block) in fixed and label(block) > key), len(blocks))
            move_before(key, slot)
            fixed.add(key)
    assert tuple(x for block in blocks for x in block) == tuple(range(1, len(word) + 1))
    return moves
