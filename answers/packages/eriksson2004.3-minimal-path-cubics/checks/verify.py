#!/usr/bin/env python3
"""Exact independent checks, using original binary words and integer arithmetic.

No Lean compilation or numerical algebra is used. This checks finite instances;
the supplied proof drafts have arbitrary length.
"""
from collections import defaultdict
from itertools import product, combinations_with_replacement
from math import prod
import json
from pathlib import Path


def column(word):
    return tuple(sum((x, y) == e for x, y in zip(word, word[1:]))
                 for e in product((0, 1), repeat=2))


def add_columns(cols):
    cols = list(cols)
    return tuple(sum(c[r] for c in cols) for r in range(4))


def quadratic_components(monomials):
    # Distinct degree-three monomials are adjacent exactly when they share
    # a variable, since their difference is then a monomial times a quadric.
    parent = list(range(len(monomials)))
    first = {}

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def union(i, j):
        parent[root(i)] = root(j)

    for i, mono in enumerate(monomials):
        for variable in set(mono):
            if variable in first:
                union(i, first[variable])
            else:
                first[variable] = i
    groups = defaultdict(set)
    for i, mono in enumerate(monomials):
        groups[root(i)].add(mono)
    return list(groups.values())


def pcount(s):
    return s // 2 + 1


def pairs(length, total):
    return [(i, total-i) for i in range(length)
            if i <= total-i < length]


def expected_fibres(length):
    return {(length+s, 0, 2, 2*length-2-s) for s in range(length-1)} | {
        (length+s, 2, 0, 2*length-2-s) for s in range(length-1)}


def enumerate_fibres(length, original=False):
    words = list(product((0, 1), repeat=length+1))
    cols = list(map(column, words)) if original else sorted(set(map(column, words)))
    if not original:
        feasible = {(a,b,c,length-a-b-c)
                    for a in range(length+1)
                    for b in range(length-a+1)
                    for c in range(length-a-b+1)
                    if abs(b-c) <= 1 and
                    ((b+c > 0) or (a in (0,length)))}
        assert set(cols) == feasible
    fibres = defaultdict(list)
    for mono in combinations_with_replacement(range(len(cols)), 3):
        fibres[add_columns(cols[i] for i in mono)].append(mono)
    disconnected = {}
    for key, monomials in fibres.items():
        comps = quadratic_components(monomials)
        if len(comps) > 1:
            disconnected[key] = comps
            assert len(comps) == 2
            s = key[0] - length
            assert sorted(map(len, comps)) == sorted((pcount(s), pcount(length-2-s)))
            # Each component has a common constant word, and all supports
            # across the two components are disjoint, not merely non-adjacent.
            supports = [set().union(*(set(m) for m in c)) for c in comps]
            assert supports[0].isdisjoint(supports[1])
            for comp in comps:
                common = set.intersection(*(set(m) for m in comp))
                assert any(cols[i] in ((length,0,0,0),(0,0,0,length)) for i in common)
    assert set(disconnected) == expected_fibres(length)
    assert sum(len(c)-1 for c in disconnected.values()) == 2*(length-1)
    choices = prod(len(c[0])*len(c[1]) for c in disconnected.values())
    assert choices == prod(pcount(s) for s in range(length-1))**4
    forced = sum(len(c[0])*len(c[1]) == 1 for c in disconnected.values())
    assert forced == {2:2,3:4,4:2}.get(length,0)
    return dict(L=length, variables=len(cols), monomials=sum(map(len,fibres.values())),
                fibres=len(fibres), disconnected=len(disconnected), cubic_parts=choices,
                indispensable=forced)


def verify_parameterization(length):
    for i in range(length):
        word = (1,)*(length-i)+(0,)*(i+1)
        assert len(word) == length+1
        assert column(word) == (i,0,1,length-1-i)
        assert column(word[::-1]) == (i,1,0,length-1-i)
    checks = 0
    for s in range(length-1):
        low = pairs(length,s)
        high = pairs(length,length+s)
        assert low == [(i,s-i) for i in range(pcount(s))]
        assert high == [(s+1+j,length-1-j)
                        for j in range(pcount(length-2-s))]
        for a,b in low:
            for c,d in high:
                for reverse in (False,True):
                    step = lambda i: (i,1,0,length-1-i) if reverse else (i,0,1,length-1-i)
                    assert add_columns([(length,0,0,0),step(a),step(b)]) == \
                           add_columns([(0,0,0,length),step(c),step(d)])
                    assert max(a,b) < min(c,d)
                    checks += 1
    return checks


def verify_word_face(length):
    actual = [w for w in product((0,1),repeat=length+1) if column(w)[1] == 0]
    expected = [(0,)*(length+1),(1,)*(length+1)] + [
        (1,)*(length-i)+(0,)*(i+1) for i in range(length)]
    assert set(actual) == set(expected)
    assert len(set(map(column,actual))) == len(actual)
    return len(actual)


def main():
    compressed = [enumerate_fibres(L) for L in range(2,12)]
    original = [enumerate_fibres(L, original=True) for L in range(2,6)]
    face_words = sum(verify_word_face(L) for L in range(2,13))
    slides = sum(verify_parameterization(L) for L in range(2,41))
    report = {"arithmetic": "exact integers", "compressed": compressed,
              "original_word_variables": original, "zero_reverse_face_words": face_words,
              "sliding_identity_cases": slides,
              "lean_compiled": False,
              "scope": "Finite checks supplement, and do not replace, arbitrary-length proof drafts."}
    out = Path(__file__).with_name('results.json')
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({"compressed_lengths":len(compressed),"original_lengths":len(original),
                      "total_cubic_monomials":sum(r['monomials'] for r in compressed+original),
                      "sliding_identities":slides,"face_words":face_words},indent=2))


if __name__ == '__main__':
    main()
