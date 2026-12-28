"""Verify the certificates with clade sets and integer arithmetic.

Requires the Python standard library. The Lean proofs do not call this script.
"""
from ast import literal_eval
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
import json
from math import comb
from pathlib import Path
import re


LEAN = Path(__file__).resolve().parents[1] / "lean" / "TripletPareto"
A = ((((0, 5), 4), (1, 3)), 2)
B = ((((0, 5), 1), (2, 4)), 3)
C = ((0, (1, 3)), ((2, 4), 5))
W = (((0, 5), (2, 4)), (1, 3))
PROFILE = (A, B, C)
FIVE = (
    ((((0, 3), 4), 2), 1),
    ((0, 4), (2, (1, 3))),
    ((0, 3), (2, (1, 4))),
    ((0, 2), ((1, 4), 3)),
)
V = (((0, 3), (1, 4)), 2)
KEEP = (0, 1, 2)
RIVAL = (0, 2, 1)
TRIPLES = tuple((a, b, c) for a, b in combinations(range(6), 2)
                for c in range(6) if c != a and c != b)
INDEX = {q: i for i, q in enumerate(TRIPLES)}


def source(stem):
    return (LEAN / (stem + ".lean")).read_text()


def table(stem, name):
    body = source(stem).split("def " + name + " ", 1)[1].split(":=", 1)[1]
    return literal_eval(body.split("\n\n", 1)[0].strip())


def read_tree(stem, name):
    line = source(stem).split("def " + name + " : Tree := ", 1)[1].splitlines()[0]
    tokens = iter(re.findall(r"\.fork|\.leaf|\d+", line))

    def tree():
        step = next(tokens)
        if step == ".leaf":
            return int(next(tokens))
        assert step == ".fork"
        return tree(), tree()

    result = tree()
    assert next(tokens, None) is None
    return result


def clusters(t):
    if isinstance(t, int):
        return frozenset((t,)), []
    a, ca = clusters(t[0])
    b, cb = clusters(t[1])
    assert a.isdisjoint(b)
    return a | b, ca + cb + [a | b]


def clade_triples(x, leaves):
    return {(a, b, c) for a, b in combinations(sorted(x), 2) for c in leaves - x}


def displayed(t):
    leaves, cs = clusters(t)
    return frozenset().union(*(clade_triples(x, leaves) for x in cs))


@lru_cache(None)
def all_trees(mask):
    """Break orientation symmetry by putting the least label on the left."""
    if mask & (mask - 1) == 0:
        return (mask.bit_length() - 1,)
    out = []
    first = mask & -mask
    sub = (mask - 1) & mask
    while sub:
        other = mask ^ sub
        if sub & first:
            out.extend((a, b) for a in all_trees(sub) for b in all_trees(other))
        sub = (sub - 1) & mask
    return tuple(out)


def code(t):
    return sum(1 << INDEX[q] for q in displayed(t))


def binary_data():
    assert tuple(read_tree("Defs", s) for s in ("inputA", "inputB", "inputC", "witness")) == PROFILE + (W,)
    assert tuple(read_tree("FiveData", "five" + s) for s in "ABCDV") == FIVE + (V,)
    assert len(set(PROFILE)) == len(PROFILE)
    assert len(set(FIVE)) == len(FIVE)
    for n, trees in [(5, FIVE + (V,)), (6, PROFILE + (W,))]:
        for t in trees:
            assert clusters(t)[0] == frozenset(range(n))
            assert len(displayed(t)) == comb(n, 3)
    assert all(KEEP not in displayed(t) for t in FIVE)
    assert all(KEEP in displayed(t) and RIVAL not in displayed(t) for t in PROFILE)
    assert RIVAL in displayed(W)
    assert KEEP in displayed(V)


def supported(profile):
    return Counter(q for t in profile for q in displayed(t))


def crosses(q, a, b):
    x, y, z = (1 << i for i in q)
    return (x & a and y & a and z & b) or (x & b and y & b and z & a)


def root_score(weights, a, b):
    return sum(w for q, w in weights.items() if crosses(q, a, b))


def certificates():
    weights = supported(PROFILE)
    assert sorted(weights.items()) == table("Defs", "weights")
    anchor = {q: w for q, w in weights.items() if 5 in q}
    marked = displayed(W) & anchor.keys()
    assert marked == set(table("ShapeData", "needed"))
    penalties = {q: 11 * w - (q in marked) for q, w in anchor.items()}
    for score, name, stem, value in [
        (weights, "bounds", "Defs", 36),
        (penalties, "anchorBounds", "AnchorData", 210),
    ]:
        bounds = table(stem, name)
        assert bounds[-1] == value
        for a in range(64):
            for b in range(64):
                if not a & b:
                    assert bounds[a] + bounds[b] + root_score(score, a, b) <= bounds[a | b]
    scores = {t: sum(weights[q] for q in displayed(t)) for t in all_trees(63)}
    assert max(scores.values()) == 36
    assert list(scores.values()).count(36) == 5
    assert all(scores[t] == 36 for t in PROFILE + (W,))
    for t in scores:
        d = displayed(t)
        p = sum(anchor.get(q, 0) for q in d)
        assert 11 * p + len(marked - d) <= 220
        assert (p == 20) == (t == W)


def check_mixtures():
    masks = table("SmallCodes", "patternTable")
    assert len(masks) == 64
    for m, block in enumerate(masks):
        assert sorted(map(code, all_trees(m))) == sorted(block)
    exceptional = {code((((a, x), (2, y)), (b, z)))
                   for x, y, z in permutations((3, 4, 5))
                   for a, b in [(0, 1), (1, 0)]}
    weak = set()
    for n, keys in [(3, ("3",)), (4, ("4",)), (5, ("5",)), (6, ("6a", "6b", "6c"))]:
        patterns = masks[(1 << n) - 1]
        good = {w for w in patterns if w & 1}
        rows = [row for key in keys for row in table("Rows" + key, "mixes" + key)]
        assert [w for w, _ in rows] == [w for w in patterns if not w & 1]
        for w, row in rows:
            total = sum(k for _, k in row)
            assert 0 < total and 60 * total + 1 < 2 ** 24
            assert all(y in good and k > 0 for y, k in row)
            slack = min(sum((v & y).bit_count() * k for y, k in row)
                        - (v & w).bit_count() * total for v in good)
            assert slack >= 0
            if slack == 0:
                weak.add((n, w))
    assert weak == {(6, w) for w in exceptional}
    rows = table("Ties", "tieRows")
    assert sorted(w for w, *_ in rows) == sorted(exceptional)
    for w, i, j, k, a, b, last in rows:
        assert len({i,j,k,a,b,last}) == 6
        assert {i,j,k,a,b,last} <= good
        for v in good:
            def g(y):
                return (v & y).bit_count()
            assert 3*g(w) <= g(i)+g(j)+g(k)
            for u, x, z in [(i,j,a),(j,i,b)]:
                assert 355*g(w)+16 <= (94*g(u)+120*g(x)+100*g(k)+
                                       24*g(z)+17*g(last)+120*(v == u))
    support = table("Profiles", "supportSix")
    w = code(W)
    assert support[:3] == [code(A),code(C),code(B)]
    assert set(support) == {v for v in good if
                            sum((v & x).bit_count() for x in support[:3]) == 3*(v & w).bit_count()}
    selectors = table("Profiles", "dualIndex")
    dual = table("Profiles", "dualRows")
    assert len(selectors) == len(patterns)
    for y, n in zip(patterns, selectors):
        d, row = dual[n]
        assert d > 0 and all(z in support and k > 0 for z, k in row)
        for v in support:
            ref = (v & w).bit_count()
            assert d*((v & y).bit_count()-ref) <= sum(k*((v & z).bit_count()-ref) for z,k in row)
    matrices = [[(x & y).bit_count() - (x & w).bit_count() for y in support] for x in support]
    assert matrices == [[8,-4,-4,1,-7,0],[-4,8,-4,-7,1,0],[-4,-4,8,3,3,0],
                        [2,-6,4,9,1,-4],[-6,2,4,1,9,-4],[0,0,0,-5,-5,8]]
    text = (LEAN.parent.parent / "docs" / "paper.tex").read_text()
    block = text.split(r"M=\begin{pmatrix}", 1)[1].split(r"\end{pmatrix}", 1)[0]
    assert [[int(n) for n in row.split("&")] for row in block.split(r"\\") if row.strip()] == matrices
    for label, x in zip(["D","E","H"], support[3:]):
        newick = re.search(r"\b" + label + r"=(\([(),\d]+\))[,\.]", text)
        assert newick and code(literal_eval(newick[1])) == x
    counts = [8,20,5,18,0,9]
    def optimum(freq):
        return all(sum(n*g for n,g in zip(freq, col)) <= 0 for col in zip(*matrices))
    assert 15*counts[0] == 2*sum(counts) and optimum(counts)
    cases = {S for r in range(1,7) for S in combinations(range(6), r)
             if optimum([int(i in S) for i in range(6)])}
    assert cases == {(0,1,2), (0,1,3,4,5)}
    avoids = table("Tiny", "avoidingMixes")
    for m in (7, 15):
        allowed = {v for v in masks[m] if not v & 1}
        for w in set(masks[m]) - allowed:
            assert any(all(y in allowed and k > 0 for y, k in row) and
                       all(sum(k * ((v & y).bit_count() - (v & w).bit_count())
                               for y, k in row) > 0 for v in allowed) for row in avoids)


def grow(t, r):
    if isinstance(t, int):
        if t != 5:
            return t
        twig = 5
        for k in range(6, 5 + r):
            twig = twig, k
        return twig
    return grow(t[0], r), grow(t[1], r)


def all_hierarchies(n, profile, witness, rival, expected, ceiling, unique):
    """Every hierarchy is a binary hierarchy with some internal edges contracted."""
    weights = supported(profile)
    counted = Counter()
    restricted = Counter()
    labels = frozenset(range(n))
    seen = set()
    winners = set()
    for t in all_trees((1 << n) - 1):
        taxa, cs = clusters(t)
        assert taxa == labels and len(cs) == n - 1 and cs[-1] == labels
        pieces = [clade_triples(x, taxa) for x in cs[:-1]]
        for k in range(n - 1):
            for idx in combinations(range(n - 2), k):
                topology = frozenset(cs[j] for j in idx)
                if topology in seen:
                    continue
                seen.add(topology)
                triples = set().union(*(pieces[j] for j in idx))
                score = sum(weights[q] for q in triples)
                counted[score] += 1
                if rival not in triples:
                    restricted[score] += 1
                if score == expected:
                    winners.add(topology)
    assert max(counted) == expected and max(restricted) == ceiling
    target = frozenset(clusters(witness)[1][:-1])
    assert target in winners
    common = frozenset.intersection(*winners)
    assert any(rival in clade_triples(x, labels) for x in common) == unique
    if unique:
        assert winners == {target}
    else:
        assert len(winners) == 5
    return dict(labels=n, hierarchies=len(seen), optimum=max(counted),
                maximizing_topologies=len(winners), excluding_rival=max(restricted))


def split_dp(n, weights, rival):
    """Record the optimum, its binary multiplicity and the best score avoiding the rival."""
    data = {1 << i: (0, 1, 0) for i in range(n)}
    for mask in range(1, 1 << n):
        if mask in data:
            continue
        a = (mask - 1) & mask
        best = avoid = -1
        ways = 0
        while a:
            b = mask ^ a
            if a < b:
                left, right = data[a], data[b]
                root = root_score(weights, a, b)
                value = left[0] + right[0] + root
                if value > best:
                    best = value
                    ways = 0
                if value == best:
                    ways += left[1] * right[1]
                if not crosses(rival, a, b):
                    avoid = max(avoid, left[2] + right[2] + root)
            a = (a - 1) & mask
        data[mask] = best, ways, avoid
    return data[(1 << n) - 1]


def lifted_profiles():
    output = []
    for r in range(1, 6):
        n = 5 + r
        profile = tuple(grow(t, r) for t in PROFILE)
        witness = grow(W, r)
        weights = supported(profile)
        assert all(KEEP in displayed(t) for t in profile)
        assert RIVAL in displayed(witness)
        assert sum(weights.values()) == 3 * comb(n, 3)
        extras = {(i, j, z) for i, j in combinations(range(5, n), 2)
                  for z in (*range(5), *range(j + 1, n))}
        assert len(extras) == 5 * comb(r, 2) + comb(r, 3)
        assert all(weights[q] == 3 for q in extras)
        assert extras <= displayed(witness)
        best = 36 + 20 * (r - 1) + 3 * len(extras)
        ceiling = best - (r - 1)
        assert sum(weights[q] for q in displayed(witness)) == best
        assert sum(weights[q] for q in displayed(profile[0])) == ceiling
        score, ways, avoid = split_dp(n, weights, RIVAL)
        assert (score, ways, avoid) == (best, 5 if r == 1 else 1, ceiling)
        output.append(dict(labels=n, binary_optima=ways, optimum=best, excluding_rival=ceiling))
    return output


def main():
    if not __debug__:
        raise RuntimeError("Use Python without optimization to enable assertions.")
    binary_data()
    certificates()
    check_mixtures()
    assert split_dp(5, supported(FIVE), KEEP) == (18, 1, 17)
    checks = dict(
        mask_certificates="passed",
        clade_patterns="passed",
        integer_dominance="passed",
        hierarchy_checks=[
            all_hierarchies(5, FIVE, V, KEEP, 18, 17, True),
            all_hierarchies(6, PROFILE, W, RIVAL, 36, 36, False),
            all_hierarchies(7, tuple(grow(t, 2) for t in PROFILE),
                            grow(W, 2), RIVAL, 71, 70, True),
        ],
        binary_dynamic_program=lifted_profiles(),
    )
    print(json.dumps(checks, indent=2))


if __name__ == "__main__":
    main()
