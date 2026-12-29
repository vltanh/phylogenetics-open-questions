"""Independent finite checks of the copy model, decoder and linked likelihood."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product, permutations
from ancestry import (TOPOLOGIES, Q, RATE, layer, histories, pair_table, probability,
                      law, posterior)


def individual_tests():
    # Enumerate the hidden routes of a fixed pair. Coalescence time is measured
    # before mutation and a missing copy at any stage has zero spin.
    for topology in TOPOLOGIES:
        clean = pair_table(topology, F(0))
        actual = pair_table(topology)
        c = (1-6*RATE)**2
        threshold = c*Q**2*F(1, 2)*(1-Q)-(1-c)
        assert threshold > 0
        for i, j in product(range(6), repeat=2):
            base, seen = clean[2*i, 2*j], actual[2*i, 2*j]
            assert c*base <= seen <= c*base+1-c
            different = (chr(ord('A')+i//2) in topology) != (chr(ord('A')+j//2) in topology)
            if i == j:
                assert base == 1
            elif different:
                assert base == Q**2 / 2
            else:
                assert base == Q * (1 + Q/2) / 2
        for a, b, d in permutations((0, 4, 8)):
            if {chr(65+a//4), chr(65+b//4)} == set(topology):
                assert actual[a, b]-actual[a, d] >= threshold
        for i, j in [(0, 4), (2, 6), (4, 5), (4, 4), (6, 7), (5, 7)]:
            weights = defaultdict(F)
            for (u, v), mass in histories(topology):
                # Histories giving the same immediate parents and founders
                # have identical likelihoods on this pair.
                key = tuple((u[x], None if u[x] is None else v[u[x]]) for x in (i, j))
                weights[key] += mass
            check = F(0)
            for key, w in weights.items():
                u = {x: k for x, (k, _) in zip((i, j), key)}
                v = dict(key)
                slots = sorted({i, j})
                total = F(0)
                spin = {None: 0, (0,): -1, (1,): 1}
                for words in product(spin, repeat=len(slots)):
                    obs = dict(zip(slots, words))
                    prob = probability((u, v), obs)
                    check += w * prob * spin[obs[i]] * spin[obs[j]]
                    total += prob
                assert total == 1
            assert check == actual[i, j]
    print("Pair and presence recursions agree with direct ancestral pruning.")


def linked_tests():
    data = {0:(1,1), 2:(1,1), 4:(1,1), 6:(1,1), 8:(0,0), 10:(0,0)}
    post = posterior([data])
    assert sum(post.values()) == 1
    assert post["AB"] == F(3709844258774563065, 4587764511873827243)
    assert post["AB"] > max(post["AC"], post["BC"])
    # Observing the same character twice on the shared inheritance history
    # is different from two independent histories.
    one = {i: w[:1] for i, w in data.items()}
    assert law("AB", data) > law("AB", one)**2
    assert law("AB", {4:None, 5:(1,), 7:(0,)}) > 0
    for older in (True, False):
        clean, mixed = layer("AB", older, F(0)), layer("AB", older)
        assert all(mixed[m] >= (1-6*RATE)*w for m,w in clean.items())
    print("Linked posterior, copy changes and event weights passed.")


if __name__ == "__main__":
    individual_tests()
    linked_tests()
