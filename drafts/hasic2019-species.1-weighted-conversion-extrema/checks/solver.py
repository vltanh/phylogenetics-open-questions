#!/usr/bin/env python3
"""Exact weighted DLC solution for a species tree with one gene cherry per taxon.

Input trees are nested two-tuples with distinct integer taxon labels.  Output
pairings use integer occurrence IDs in the inspector's traversal, never full
root-to-node paths.  Traversals are iterative so caterpillars need no Python
recursion.  Arithmetic accepts fractions.Fraction for exact rational weights.
"""
from __future__ import annotations
from fractions import Fraction
import json


def is_leaf(tree):
    return isinstance(tree, int)


def taxa(tree):
    result, pending = [], [tree]
    while pending:
        node = pending.pop()
        if is_leaf(node):
            result.append(node)
        else:
            pending.extend((node[1], node[0]))
    return tuple(result)


def transform(tree, tip, fork):
    values, pending = [], [(tree, False)]
    while pending:
        node, finish = pending.pop()
        if is_leaf(node):
            values.append(tip(node))
        elif finish:
            right, left = values.pop(), values.pop()
            values.append(fork(left, right))
        else:
            pending.extend(((node, True), (node[1], False), (node[0], False)))
    assert len(values) == 1
    return values[0]


def doubled(tree):
    return transform(tree, lambda a: (a,a), lambda a,b: (a,b))


def merge(left, right):
    if left is None:
        return right
    if right is None:
        return left
    return (left, right)


def same_tree(A, B):
    pending = [(A,B)]
    while pending:
        a,b = pending.pop()
        if is_leaf(a) or is_leaf(b) or a is None or b is None:
            if a != b:
                return False
        else:
            pending.extend(((a[0],b[0]),(a[1],b[1])))
    return True


def baseline(tree):
    return transform(tree, lambda a: ('D',('G',a),('G',a)), lambda a,b: ('S',a,b))


def lost_copy(tree):
    return transform(tree, lambda a: ('L',), lambda a,b: ('S',a,b))


def inspect_history(species, history):
    """Read literal events; IDs are allocated when a parent discovers children."""
    events = {'D': {}, 'L': {}}
    records = [None]
    pending = [(species,history,0)]
    while pending:
        s,h,node = pending.pop()
        if h[0] == 'L':
            assert len(h) == 1
            events['L'][node] = s
            records[node] = ('L',)
        elif h[0] == 'G':
            assert is_leaf(s) and h == ('G',s)
            records[node] = ('G',s)
        else:
            assert h[0] in ('D','S') and len(h) == 3
            left,right = len(records),len(records)+1
            records.extend((None,None))
            records[node] = (h[0],left,right)
            if h[0] == 'D':
                events['D'][node] = s
                pending.extend(((s,h[2],right),(s,h[1],left)))
            else:
                assert not is_leaf(s)
                pending.extend(((s[1],h[2],right),(s[0],h[1],left)))
    projections = [None]*len(records)
    for node in reversed(range(len(records))):
        rec = records[node]
        if rec[0] == 'G':
            projections[node] = rec[1]
        elif rec[0] in ('D','S'):
            projections[node] = merge(projections[rec[1]],projections[rec[2]])
    return projections[0],events


def value(species, history, pairing, d, l, c):
    _, events = inspect_history(species, history)
    assert len(pairing) == len(set(x for x, _ in pairing))
    assert len(pairing) == len(set(y for _, y in pairing))
    for x, y in pairing:
        assert x in events['D'] and y in events['L']
        assert same_tree(events['D'][x], events['L'][y])
    C = len(pairing)
    return d * (len(events['D'])-C) + l * (len(events['L'])-C) + c*C


def solve(species, d, l, c):
    if min(d,l,c) < 0:
        raise ValueError('The theorem requires nonnegative event costs.')
    labels = taxa(species)
    if len(set(labels)) != len(labels):
        raise ValueError('Species labels must be unique.')
    m = len(labels)
    if m*d <= d+m*c:
        history,pairing = baseline(species),()
        kind = 'LCA'
    else:
        history = ('D',baseline(species),lost_copy(species))
        _,events = inspect_history(species,history)
        duplicates = {s:x for x,s in events['D'].items() if is_leaf(s)}
        losses = {s:x for x,s in events['L'].items()}
        pairing = tuple((duplicates[s],losses[s]) for s in labels)
        kind = 'ancestral reserve'
    assert same_tree(inspect_history(species,history)[0],doubled(species))
    score = value(species,history,pairing,d,l,c)
    assert score == min(m*d,d+m*c)
    return {'value':score,'kind':kind,'history':history,'pairing':pairing}


if __name__ == '__main__':
    S = ((0,1),(2,3))
    result = solve(S,Fraction(2),Fraction(1),Fraction(1))
    result['value'] = str(result['value'])
    print(json.dumps(result,indent=2))
