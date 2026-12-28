"""Enumerate all minimal definitive systems through eight leaves. Python standard library."""
from collections import Counter, defaultdict
from functools import cache
from math import prod
from pathlib import Path
from runpy import run_path

# Share the edge-insertion and four-point implementation with the companion upper-bound project.
companion = run_path(str(Path(__file__).resolve().parents[1] / 'dowden2010.3-definitive-quartets' / 'verify.py'))
trees = companion['trees']
leaf_distances = companion['leaf_distances']
quartet_types = companion['quartet_types']


def shape(tree):
    adjacent = defaultdict(list)
    for u, v in tree:
        adjacent[u].append(v)
        adjacent[v].append(u)

    def rooted(v, parent):
        return '(' + ''.join(sorted(rooted(w, v) for w in adjacent[v] if w != parent)) + ')'

    return min(rooted(v, None) for v in adjacent if v < 0)


def profiles(n):
    all_profiles = []
    representatives = {}
    for tree in trees(n):
        profile = quartet_types(leaf_distances(tree, n), n)
        packed = tuple(sum(1 << i for i, y in enumerate(profile) if y == x) for x in range(3))
        representatives.setdefault(shape(tree), len(all_profiles))
        all_profiles.append(packed)
    assert len(all_profiles) == len(set(all_profiles)) == prod(range(1, 2*n-4, 2))
    return all_profiles, representatives


def conflicts(all_profiles, index, size):
    target = all_profiles[index]
    universe = (1 << size) - 1
    differences = {universe ^ ((target[0] & other[0]) | (target[1] & other[1]) |
                               (target[2] & other[2]))
                   for i, other in enumerate(all_profiles) if i != index}
    minimal = []
    for candidate in sorted(differences, key=lambda h: (h.bit_count(), h)):
        if all(edge & candidate != edge for edge in minimal):
            minimal.append(candidate)
    return minimal


def enumerate_minimal(edges, size):
    hits = [sum(1 << i for i, edge in enumerate(edges) if edge >> q & 1) for q in range(size)]
    histogram = Counter()

    def search(unhit, private, available):
        if not unhit:
            histogram[len(private)] += 1
            return
        first = (unhit & -unhit).bit_length() - 1
        choices = edges[first] & available
        while choices:
            bit = choices & -choices
            choices ^= bit
            available ^= bit
            hit = hits[bit.bit_length()-1]
            surviving = [p & ~hit for p in private]
            if all(surviving):
                search(unhit & ~hit, surviving + [hit & unhit], available)

    search((1 << len(edges))-1, [], (1 << size)-1)
    return histogram


def exact(n):
    from math import comb
    all_profiles, representatives = profiles(n)
    maxima = []
    for form, index in representatives.items():
        edges = conflicts(all_profiles, index, comb(n, 4))
        histogram = enumerate_minimal(edges, comb(n, 4))
        maxima.append(max(histogram))
        print(n, form, 'conflicts', len(edges), 'sizes', dict(sorted(histogram.items())), flush=True)
    return sorted(maxima)


@cache
def balanced(n):
    if n < 6:
        return n-3
    a, b = n//2, (n+1)//2
    return balanced(a) + balanced(b) + (a-1)*(b-1)


if __name__ == '__main__':
    for n, expected in [(4, [1]), (5, [2]), (6, [4, 4]), (7, [7, 7]), (8, [9, 10, 11, 11])]:
        assert exact(n) == expected
    for n in range(3, 4097):
        h = n.bit_length()-1
        assert balanced(n) == n*(n-1)//2-(h+1)*n+2**(h+1)-1
    print('Exact extrema and closed balanced counts verified.')
