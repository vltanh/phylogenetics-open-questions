"""Flat split recognition by an anchor and the cocomparability bigraph test.

Input JSON: n and splits, each split given by the labels on one side (0..n-1).
"""
import argparse
from itertools import combinations, permutations, product
import json
import sys


def alternates(bits):
    """A third, alternating run witnesses a forbidden ABA or BAB."""
    previous = None
    switched = False
    for bit in bits:
        if previous is not None and previous != bit:
            if switched:
                return True
            switched = True
        previous = bit
    return False


def pair_ok(order, a, b):
    difference = a ^ b
    return not alternates((a >> x) & 1 for x in order if (difference >> x) & 1)


def signs_for_order(n, sides, order):
    full = (1 << n) - 1
    graph = [[] for _ in sides]
    for i,j in combinations(range(len(sides)), 2):
        same = pair_ok(order, sides[i], sides[j])
        opposite = pair_ok(order, sides[i], sides[j] ^ full)
        if not same and not opposite:
            return None
        if same != opposite:
            parity = int(opposite)
            graph[i].append((j, parity))
            graph[j].append((i, parity))
    signs = [None]*len(sides)
    for root in range(len(sides)):
        if signs[root] is not None:
            continue
        signs[root] = 0
        stack = [root]
        while stack:
            i = stack.pop()
            for j, parity in graph[i]:
                implied = signs[i] ^ parity
                if signs[j] is None:
                    signs[j] = implied
                    stack.append(j)
                elif signs[j] != implied:
                    return None
    return signs


def recognize_by_order(n, sides):
    for order in permutations(range(n)):
        if len(order) > 1 and order[0] > order[-1]:
            continue
        signs = signs_for_order(n, sides, order)
        if signs is not None:
            return {'order': order, 'flips': signs}
    return None


def lists_of_circuits(n, sides):
    domains = []
    for q in combinations(range(n),4):
        mask = sum(1 << x for x in q)
        def orient(s):
            s &= mask
            return s if s & (1 << q[0]) else s ^ mask
        observed = {orient(s) for s in sides}
        possible = []
        for k in range(3):
            for extra in combinations(q[1:],k):
                positive = (1 << q[0]) | sum(1 << x for x in extra)
                if positive not in observed:
                    possible.append((positive, mask ^ positive))
        domains.append(possible)
    return domains


def valid_circuits(circuits):
    """Nonzero, support and sign-symmetry axioms hold by construction."""
    signed = list(circuits) + [(n,p) for p,n in circuits]
    for (p,n), (r,s) in combinations(signed, 2):
        if p == s and n == r:
            continue
        conflicts = (p & s) | (n & r)
        while conflicts:
            e = conflicts & -conflicts
            conflicts ^= e
            allowed_plus = (p | r) & ~e
            allowed_minus = (n | s) & ~e
            if not any(not (z & ~allowed_plus or w & ~allowed_minus) for z,w in signed):
                return False
    return True


def recognize_by_circuits(n, sides):
    domains = lists_of_circuits(n,sides)
    for assignment in product(*domains):
        if valid_circuits(assignment):
            return {'circuits': assignment}
    return None


def slash_free(n, rows):
    """Test for orders avoiding the Slash matrix by linked ordered pairs."""
    m = len(rows)
    graph = {}
    for i, j in combinations(range(m), 2):
        a, b = rows[i], rows[j]
        left = [x for x in range(n) if (a & ~b) >> x & 1]
        right = [x for x in range(n) if (b & ~a) >> x & 1]
        for x in left:
            for y in right:
                for r, s, u, v in ((i, j, x, y), (j, i, y, x)):
                    p, q = (0, r, s), (1, u, v)
                    graph.setdefault(p, []).append(q)
                    graph.setdefault(q, []).append(p)
    seen = set()
    for node in graph:
        if node in seen:
            continue
        component = {node}
        stack = [node]
        while stack:
            v = stack.pop()
            if (v[0], v[2], v[1]) in component:
                return False
            for neighbor in graph[v]:
                if neighbor not in component:
                    component.add(neighbor)
                    stack.append(neighbor)
        seen.update(component)
    return True


def recognize(n, sides):
    """Find a taxon for which the sides excluding it admit an ABA-free order."""
    full = (1 << n) - 1
    for x in range(n):
        rows = [s ^ full if s >> x & 1 else s for s in sides]
        if slash_free(n, rows):
            return {'anchor': x}
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--method',choices=['anchor','order','circuits','deficit'],default='anchor')
    args = parser.parse_args()
    data=json.load(sys.stdin)
    n=data['n']
    if type(n) is not int or n < 1:
        raise ValueError('n must be a positive integer')
    sides=[]
    for group in data['splits']:
        if any(type(x) is not int or x<0 or x>=n for x in group) or len(set(group))!=len(group):
            raise ValueError('invalid labels')
        if not 0 < len(group) < n:
            raise ValueError('a split requires two nonempty blocks')
        sides.append(sum(1 << x for x in group))
    if args.method == 'anchor':
        fit = recognize(n, sides)
    elif args.method == 'deficit':
        from deficit import recognize_by_deficit
        full = recognize_by_deficit(n, sides)
        fit = None if full is None else {'full_system': sorted(full)}
    else:
        fit=(recognize_by_order if args.method=='order' else recognize_by_circuits)(n,sides)
    print(json.dumps({'flat':fit is not None,'witness':fit}))


if __name__=='__main__':
    main()
