"""Cross-check against the pinned RealLCA helper_functions on PYTHONPATH."""
from collections import defaultdict
from itertools import product

from helper_functions import X1, X2_resp_Y2, get_R_plus

from caterpillar import approximate
from verify import encoding, order, subsets


def realizable(taxon_count, pairs):
    relation = defaultdict(set)
    for lower, upper in pairs:
        relation[lower].add(upper)
    closure = get_R_plus(dict(relation), set(range(taxon_count)))
    return X1(closure)[0] and X2_resp_Y2(dict(relation), closure)[0]


def check_encodings():
    for k in range(1, 4):
        guards, arcs = encoding(k)
        tokens = list(product(range(k), range(2)))
        for subset in subsets(guards + arcs):
            official = realizable(1 + 3*k, [(p, q) for _, _, p, q, _, _ in subset])
            split = order(tokens, [(i, j) for i, j, *_ in subset]) is not None
            assert official == split, (k, subset, official)


def check_cycles_and_singletons():
    rows = [
        [0, 1, 0, 2, 4], [0, 2, 1, 2, 3], [1, 2, 0, 1, 1],
        [0, 0, 0, 0, 8], [0, 0, 0, 1, 2], [0, 1, 0, 0, 20],
        [3, 3, 1, 2, 5], [0, 3, 1, 2, 0], [2, 0, 1, 0, 6],
    ]
    proper_cycle = [((0, 1), (0, 2)), ((0, 2), (1, 2)), ((1, 2), (0, 1))]
    assert realizable(4, proper_cycle)
    assert not realizable(4, [((0, 1), (0, 0)), ((0, 0), (0, 1))])
    for subset in subsets(rows):
        _, retained = approximate(4, subset)
        assert realizable(4, [(p, q) for p, q, _ in retained])
        eligible_weight = sum(weight for a, b, c, d, weight in subset
                              if c != d or a == b == c)
        assert 3 * sum(weight for _, _, weight in retained) >= eligible_weight


if __name__ == "__main__":
    check_encodings()
    check_cycles_and_singletons()
    print("Encoded relations, singleton requests and cyclic input checks agree with RealLCA.")
