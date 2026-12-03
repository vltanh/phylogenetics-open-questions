"""Independent exact JC pruning and population-rate correction checks."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from correct import LEAVES, SPLITS, correct, pattern_moments


def jc(x, y, f):
    return (1+3*f)/4 if x == y else (1-f)/4


def joint_laws(leaves, blocks):
    for states in product(*(law for _, law in blocks)):
        f = list(leaves)
        mass = prod(prob for prob, _ in states)
        for (indices, _), (_, values) in zip(blocks, states):
            for i, value in zip(indices, values):
                f[i] = value
        yield mass, tuple(f)


def direct_distribution(split, edges, central):
    table = {}
    for states in product(range(4), repeat=4):
        total = F(0)
        for p, leaves in edges:
            for q, length in central:
                total += p*q*sum(
                    jc(u, v, length) * prod(
                        jc(u if i in split else v, states[i], leaves[i]) for i in LEAVES
                    ) / 4 for u, v in product(range(4), repeat=2)
                )
        table[states] = total
    assert sum(table.values()) == 1
    return table


def compare(split, arbitrary_leaves, blocks, central):
    edges = list(joint_laws(arbitrary_leaves, blocks))
    c, q = pattern_moments(direct_distribution(split, edges, central))
    recovered, t, leaves, ratios, corrected = correct(c, q)
    assert recovered == split
    assert t == sum(p*x for p,x in central)
    expected = [sum(p*f[i] for p,f in edges) for i in LEAVES]
    assert leaves == dict(enumerate(expected))
    for i,j in combinations(sorted(LEAVES),2):
        pair = frozenset((i,j))
        joint = sum(p*f[i]*f[j] for p,f in edges)
        assert ratios[pair] == joint/(expected[i]*expected[j])
        eta = t if len(pair & split) == 1 else 1
        assert corrected[pair] == eta*expected[i]*expected[j]
    return c, corrected


def pair_product(c, split):
    return c[split]*c[LEAVES-split]


def verify():
    base = (F(8,9), F(10,11), F(13,15), F(1,2))
    mixed = ((F(2,5), (F(1,7), F(6,7))), (F(3,5), (F(5,7), F(2,7))))
    positive = ((F(3,10), (F(1,5), F(2,9))), (F(7,10), (F(4,5), F(6,7))))
    random_center = ((F(1,4), F(1,2)), (F(3,4), F(3,4)))
    count = 0
    for s in SPLITS:
        for i,j in combinations(sorted(LEAVES),2):
            compare(s, base, [((i,j), mixed)], random_center)
            count += 1
        for pair in SPLITS:
            compare(s, base, [(tuple(sorted(pair)), mixed),
                              (tuple(sorted(LEAVES-pair)), positive)], random_center)
            count += 1
        compare(s, base, [], random_center)
        count += 1

    full, low = F(1), F(1,100)
    suspect = ((F(9,20), (full, full)), (F(1,20), (full,low)),
               (F(1,20), (low,full)), (F(9,20), (low,low)))
    t = F(9,10)
    true = frozenset((0,2))
    raw, repaired = compare(true, (t,t,t,t), [((0,1), suspect)], ((F(1), t),))
    assert max(SPLITS, key=lambda s:pair_product(raw,s)) == frozenset((0,1))
    assert max(SPLITS, key=lambda s:pair_product(repaired,s)) == true
    print(f"{count} exact quartet tests plus a source-model long-branch attraction fixture.")


if __name__ == "__main__":
    verify()
