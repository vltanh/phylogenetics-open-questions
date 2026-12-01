"""Finite independent checks of term compression, the regular template, and the sampler."""
from collections import Counter
from fractions import Fraction
from itertools import groupby, permutations, product
from math import comb
from random import Random

rng = Random(65621)


def partition(term, selected, threshold):
    pieces = []

    def visit(node, is_root=False):
        if isinstance(node, int):
            members = [node] if node in selected else []
            form, holes, branches = node, 0, 0
        else:
            children = [visit(child) for child in node]
            members = [x for _, _, group in children for x in group]
            holes = sum(count for _, count, _ in children)
            branches = sum(count > 0 for _, count, _ in children)
            form = tuple(tree for tree, _, _ in children)
        if len(members) >= threshold or branches == 2 or is_root:
            assert holes <= 2
            pieces.append((form, list(members), holes))
            return None, 1, []
        return form, holes, members

    visit(term, True)
    return pieces


def evaluate(tree, marks, holes):
    if tree is None:
        return next(holes)
    if isinstance(tree, int):
        return (tree % 3 + marks.get(tree, 0)) % 3
    child = [evaluate(x, marks, holes) for x in tree]
    return (2 - child[0]) % 3 if len(child) == 1 else (child[0] + 1) * (child[1] + 2) % 3


def ordered(tree):
    if isinstance(tree, int):
        return [tree]
    return [n for child in tree for n in ordered(child)]


def term_checks():
    replacements = checked = cuts = 0
    for test in range(90):
        size = rng.randrange(28, 85)
        active = list(range(size))
        rng.shuffle(active)
        while len(active) > 1:
            at = rng.randrange(len(active)-1)
            node = tuple(active[at:at+2])
            if rng.random() < .5:
                node = (node,)
            active[at:at+2] = [node]
        term = active[0]
        selected = set(rng.sample(range(size), 3*size//4))
        leaves = [x for x in ordered(term) if x in selected]
        threshold = rng.randrange(3, 10)
        pieces = partition(term, selected, threshold)
        assert len(pieces) <= 2*len(selected)/threshold+1
        representatives, color = {}, {}
        for j, (form, members, holes) in enumerate(pieces):
            assert len(members) <= 2*threshold
            assert sum(in_piece for in_piece, _ in groupby(x in members for x in leaves)) <= 3
            seen = {}
            for x in members:
                color[x] = j
                kind = tuple(evaluate(form, {x: mark}, iter(states))
                             for mark in (1, 2, 3) for states in product(range(3), repeat=holes))
                representatives[x] = seen.setdefault(kind, x)
        assert color.keys() == selected
        cuts += len(pieces)
        for _ in range(140):
            triple = rng.sample(leaves, 3)
            if len({color[x] for x in triple}) < 3:
                continue
            rep = [representatives[x] for x in triple]
            marks = dict(zip(triple, (1, 2, 3)))
            new_marks = dict(zip(rep, (1, 2, 3)))
            assert evaluate(term, marks, iter(())) == evaluate(term, new_marks, iter(()))
            checked += 1
            replacements += triple != rep
    assert replacements > 100
    print(f"90 terms, {cuts} pieces, {checked} separated triples, {replacements} nonidentity replacements")


def gadget(d):
    m = 3**d
    triples = {}
    for h in (3**j for j in range(d)):
        for offset in range(0, m, 3*h):
            groups = [range(offset+i*h, offset+(i+1)*h) for i in range(3)]
            for a, b, c in product(*groups):
                assert (a, b, c) not in triples
                triples[a, b, c] = Fraction(1, d*(m//(3*h))*h**3)
    assert sum(triples.values()) == 1
    degree = Counter()
    for i, j in ((0, 1), (0, 2), (1, 2)):
        projection = Counter()
        for t, w in triples.items():
            projection[t[i]] += w
            projection[t[j]] += w
        assert max(projection.values()) <= Fraction(3, m)
        degree.update(projection)
    assert set(degree.values()) == {Fraction(6, m)}
    return len(triples)


def sampler_checks():
    count = orthogonal = 0
    for p in (2, 3, 5):
        vectors = list(product(range(p), repeat=4))
        def dot(a, b):
            return sum(i*j for i, j in zip(a, b)) % p
        for difference in vectors[1:]:
            assert set(Counter(dot(difference, y) for y in vectors).values()) == {p**3}
            orthogonal += 1
        for _ in range(160):
            x = rng.sample(vectors, rng.randrange(1, min(32, len(vectors))))
            y = rng.sample(vectors, rng.randrange(1, min(32, len(vectors))))
            w = Fraction(rng.randrange(101), 100)
            hits = sum(dot(a, b) < int(p*w) for a, b in product(x, y))
            assert abs(hits - w*len(x)*len(y)) <= Fraction(2, p)*len(vectors)**2
            count += 1
    print(f"{orthogonal} nonzero vector differences, {count} weighted rectangles")


def recurrence():
    s = [0]
    for n in range(1, 111):
        s.append(max(s[b]+comb(n-b, 3)+2*b*comb(n-b, 2)+(n-b)*comb(b, 2)
                     for b in range(n)))
        if n >= 3:
            # s/(3 choose(n,3)) > 2*(sqrt(3)-1)/3.
            B = comb(n, 3)
            assert (s[n]+2*B)**2 > 12*B**2
    assert s[:11] == [0, 0, 0, 2, 7, 16, 32, 55, 87, 130, 184]
    print("level-one recurrence and strict bound through n=110")


if __name__ == "__main__":
    term_checks()
    print("template depths 1–4:", [gadget(d) for d in range(1, 5)])
    sampler_checks()
    recurrence()
