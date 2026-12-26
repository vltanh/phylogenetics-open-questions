#!/usr/bin/env python3
"""Exact reference merger for the explicitly defined ghost-transparent model.

'-' is a real gap; '~' is a transparent ghost; every other character is a
residue label. This is not a nucleotide tokenizer or a MACSE replacement.
Only cross-profile gap states are stored. Internal pair scores are constant.
"""
from __future__ import annotations
import argparse
import itertools
import json
from typing import Callable

BASE, LEFT, RIGHT = 0, 1, 2


def pairs(n):
    return tuple(itertools.combinations(range(n), 2))


def event(a, b):
    if a == '~' or b == '~' or a == b == '-':
        return None
    if a == '-':
        return RIGHT
    if b == '-':
        return LEFT
    return BASE


def canonical(mode, opening):
    return mode if mode and opening[mode - 1] else BASE


def update(state, column, edges, opens, extends, mismatch=1):
    out = list(state)
    cost = 0
    for k, (i, j) in enumerate(edges):
        new = event(column[i], column[j])
        if new is None:
            continue
        if new == BASE:
            cost += mismatch * (column[i] != column[j])
        else:
            cost += extends[k][new - 1]
            if state[k] != new:
                cost += opens[k][new - 1]
        out[k] = canonical(new, opens[k])
    return tuple(out), cost


def columnize(rows):
    if not rows:
        return []
    if len(set(map(len, rows))) != 1:
        raise ValueError('All rows in each profile must have the same length')
    return list(zip(*rows))


def projected_score(rows, opening=(2, 2), extension=(1, 1), mismatch=1):
    """Independent definition: materialize every pair projection, count runs."""
    cols = columnize(rows)
    total = 0
    for i, j in pairs(len(rows)):
        projected = [(c[i], c[j]) for c in cols
                     if c[i] != '~' and c[j] != '~' and not c[i] == c[j] == '-']
        previous = None
        for a, b in projected:
            if a == '-':
                orientation = RIGHT
            elif b == '-':
                orientation = LEFT
            else:
                orientation = BASE
            if orientation == BASE:
                total += mismatch * (a != b)
            else:
                total += extension[orientation - 1]
                if previous != orientation:
                    total += opening[orientation - 1]
            previous = orientation
    return total


def merge_profiles(a, b, opening=(2, 2), extension=(1, 1), mismatch=1,
                   extra: Callable[[str, tuple[str, ...]], int] | None = None):
    """Return an exact optimal interleaving and a traceback certificate.

    `extra(move, column)` adds an arbitrary nonnegative, history-independent
    cost per output column. It can score annotated events; no annotation is
    inferred here. Output rows retain all input residue and ghost symbols.
    """
    if min(*opening, *extension, mismatch) < 0:
        raise ValueError('This formalized reference uses nonnegative costs')
    ac, bc = columnize(a), columnize(b)
    p, q = len(a), len(b)
    edges = tuple((i, p+j) for i in range(p) for j in range(q))
    opens = (tuple(opening),) * len(edges)
    extends = (tuple(extension),) * len(edges)
    gap_a, gap_b = ('-',) * p, ('-',) * q
    zero = (BASE,) * len(edges)
    table = {(0, 0): {zero: 0}}
    previous = {}
    transitions = 0
    for level in range(len(ac) + len(bc) + 1):
        for i in range(max(0, level-len(bc)), min(len(ac), level)+1):
            j = level-i
            states = table.get((i, j), {})
            choices = []
            if i < len(ac):
                choices.append(('L', i+1, j, ac[i] + gap_b))
            if j < len(bc):
                choices.append(('R', i, j+1, gap_a + bc[j]))
            if i < len(ac) and j < len(bc):
                choices.append(('D', i+1, j+1, ac[i] + bc[j]))
            for state, cost in states.items():
                for label, ni, nj, col in choices:
                    ns, delta = update(state, col, edges, opens, extends, mismatch)
                    local = 0 if extra is None else extra(label, col)
                    if local < 0:
                        raise ValueError('extra must be nonnegative')
                    candidate = cost + delta + local
                    target = table.setdefault((ni, nj), {})
                    transitions += 1
                    if ns not in target or candidate < target[ns]:
                        target[ns] = candidate
                        previous[(ni, nj, ns)] = (i, j, state, label, col)
    end = table[(len(ac), len(bc))]
    winner = min(end, key=lambda state: (end[state], state))
    cross_cost = end[winner]
    cursor = (len(ac), len(bc), winner)
    columns, moves = [], []
    while cursor[:2] != (0, 0):
        i, j, state, label, col = previous[cursor]
        columns.append(col)
        moves.append(label)
        cursor = i, j, state
    columns.reverse()
    moves.reverse()
    out_rows = [''.join(c[i] for c in columns) for i in range(p+q)]
    internal = projected_score(a, opening, extension, mismatch) + projected_score(b, opening, extension, mismatch)
    return {'cost': internal + cross_cost, 'internal_cost': internal,
            'cross_and_extra_cost': cross_cost, 'rows': out_rows,
            'moves': ''.join(moves), 'states_visited': sum(map(len, table.values())),
            'maximum_states_at_cell': max(map(len, table.values())),
            'transitions': transitions,
            'memory_factor_bound': (1 + bool(opening[0]) + bool(opening[1])) ** (p*q)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON with profile_a and profile_b row lists')
    args = parser.parse_args()
    data = json.load(open(args.input))
    answer = merge_profiles(data['profile_a'], data['profile_b'],
        tuple(data.get('opening', [2, 2])), tuple(data.get('extension', [1, 1])),
        data.get('mismatch', 1))
    print(json.dumps(answer, indent=2))


if __name__ == '__main__':
    main()
