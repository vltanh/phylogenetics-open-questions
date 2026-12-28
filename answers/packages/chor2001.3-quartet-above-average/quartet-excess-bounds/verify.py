"""Independently rescore constructive certificates and enumerate five-taxon topologies."""

from itertools import combinations, permutations, product
from random import Random
from guarantee import certificate


def vote(tree, four):
    pos = {v: 1 << i for i, v in enumerate(four)}
    selected = set()
    def depth(t):
        if isinstance(t, tuple):
            m = depth(t[0]) | depth(t[1])
        else:
            m = pos.get(t, 0)
        if m.bit_count() == 2:
            selected.add(m if m & 1 else 15 ^ m)
        return m
    depth(tree)
    assert len(selected) == 1
    return (3, 5, 9).index(selected.pop())


def check(n, data):
    t, lower = certificate(n, data)
    score = sum(w[vote(t, f)] for f, w in data.items())
    weight = sum(map(sum, data.values()))
    assert 3*score-weight >= lower and 49*lower >= n


def pentagon():
    data = {}
    for f in combinations(range(5), 4):
        omitted = next(i for i in range(5) if i not in f)
        partner = next(x for x in f[1:] if (x + f[0]) % 5 == (2*omitted) % 5)
        data[f] = tuple(int(j == f.index(partner)-1) for j in range(3))
    scores = []
    for a,b,c,d,e in permutations(range(5)):
        tree = ((a,b),(e,(c,d)))
        scores.append(sum(row[vote(tree, f)] for f,row in data.items()))
    assert set(scores) == {1, 2} and scores.count(2) == 80
    check(5, data)


def main():
    pentagon()
    fours = list(combinations(range(5), 4))
    for ballot in product(range(3), repeat=5):
        check(5, {f: tuple(int(w == i) for i in range(3)) for f,w in zip(fours, ballot)})
    rng = Random(197)
    for n in (8, 19, 48, 49, 50, 97):
        fs = [(0,1,2,i) for i in range(3,n)]
        check(n, {f: tuple(int(i == winner) for i in range(3))
                  for f, winner in zip(fs, [rng.randrange(3) for _ in fs])})
    data = {tuple(range(i,i+4)): (1,0,0) for i in range(0,148,4)}
    check(148, data)
    print("243 complete five-taxon lists, the pentagon's 120 cherry representations,")
    print("six connected inputs (including the rounding boundaries), and 37 disjoint components passed.")


if __name__ == '__main__':
    main()
