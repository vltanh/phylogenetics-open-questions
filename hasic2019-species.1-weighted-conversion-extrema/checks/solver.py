#!/usr/bin/env python3
"""Exact weighted DLC solution for a species tree with one gene cherry per taxon.

Input trees are nested two-tuples with distinct integer taxon labels.  The
solver returns an actual extended history and an explicit same-species pairing.
All arithmetic accepts fractions.Fraction (recommended for noninteger weights).
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
import json


def is_leaf(tree):
    return isinstance(tree, int)


def taxa(tree):
    if is_leaf(tree):
        return (tree,)
    return taxa(tree[0]) + taxa(tree[1])


def doubled(tree):
    if is_leaf(tree):
        return (tree, tree)
    return (doubled(tree[0]), doubled(tree[1]))


def merge(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return (left, right)


def baseline(tree):
    if is_leaf(tree):
        return ('D', ('G', tree), ('G', tree))
    return ('S', baseline(tree[0]), baseline(tree[1]))


def lost_copy(tree):
    if is_leaf(tree):
        return ('L',)
    return ('S', lost_copy(tree[0]), lost_copy(tree[1]))


def inspect_history(species, history):
    """Read raw events and projection; reject a malformed model history."""
    events = {'D': {}, 'L': {}}
    def walk(s, h, address):
        if h[0] == 'L':
            assert len(h) == 1
            events['L'][address] = s
            return None
        if h[0] == 'G':
            assert is_leaf(s) and h == ('G', s)
            return s
        assert h[0] in ('D', 'S') and len(h) == 3
        if h[0] == 'D':
            events['D'][address] = s
            return merge(walk(s, h[1], address + (0,)), walk(s, h[2], address + (1,)))
        assert not is_leaf(s)
        return merge(walk(s[0], h[1], address + (0,)), walk(s[1], h[2], address + (1,)))
    project = walk(species, history, ())
    return project, events


def value(species, history, pairing, d, l, c):
    project, events = inspect_history(species, history)
    assert len(pairing) == len(set(x for x, _ in pairing))
    assert len(pairing) == len(set(y for _, y in pairing))
    for x, y in pairing:
        assert x in events['D'] and y in events['L']
        assert events['D'][x] == events['L'][y]
    C = len(pairing)
    return d * (len(events['D']) - C) + l * (len(events['L']) - C) + c * C


def solve(species, d, l, c):
    if min(d, l, c) < 0:
        raise ValueError('The theorem requires nonnegative event costs.')
    labels = taxa(species)
    if len(set(labels)) != len(labels):
        raise ValueError('Species labels must be unique.')
    m = len(labels)
    if m * d <= d + m * c:
        history, pairing = baseline(species), ()
        kind = 'LCA'
    else:
        history = ('D', baseline(species), lost_copy(species))
        _, events = inspect_history(species, history)
        duplicates = {s: x for x, s in events['D'].items() if is_leaf(s)}
        losses = {s: x for x, s in events['L'].items()}
        pairing = tuple((duplicates[s], losses[s]) for s in labels)
        kind = 'ancestral reserve'
    assert inspect_history(species, history)[0] == doubled(species)
    score = value(species, history, pairing, d, l, c)
    assert score == min(m * d, d + m * c)
    return {'value': score, 'kind': kind, 'history': history, 'pairing': pairing}


if __name__ == '__main__':
    S = ((0, 1), (2, 3))
    result = solve(S, Fraction(2), Fraction(1), Fraction(1))
    result['value'] = str(result['value'])
    print(json.dumps(result, indent=2))
