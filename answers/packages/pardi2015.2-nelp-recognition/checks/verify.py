"""Independent literal-graph path enumeration versus the reduction and DP."""

from collections import Counter
from itertools import product
from random import Random
import json
from nelp import Network, caterpillar, capped_dp, is_nelp, collision_witness
from nelp import subset_collision, subset_collision_bitset


def enumerate_paths(net, source):
    """All weighted directed paths, including the empty path; no DP or sums code."""
    out = net.outgoing()
    answer = [[] for _ in range(net.n)]

    def visit(u, length, path):
        answer[u].append((length, path))
        for v, weights in out[u]:
            for w in weights:
                visit(v, length + w, path + ((u, v, w),))

    visit(source, 0, ())
    return answer


def valid_witness(net, pair):
    p, q = pair
    assert p != q and p and q
    assert p[0][0] == q[0][0] == 0 and p[-1][1] == q[-1][1]
    assert sum(e[2] for e in p) == sum(e[2] for e in q)
    arc_map = {(u, v): set(ws) for u, v, ws in net.arcs}
    for path in [p, q]:
        assert all(w in arc_map[u, v] for u, v, w in path)
        assert all(e[1] == f[0] for e, f in zip(path, path[1:]))


def literal_nelp(net):
    pair_count = 0
    okay = True
    for u in range(net.n):
        paths = enumerate_paths(net, u)
        for at_v in paths:
            pair_count += 1
            values = [d for d, _ in at_v]
            if len(values) != len(set(values)):
                okay = False
    return okay, pair_count


def check_one(net):
    exact = enumerate_paths(net, 0)
    counts = capped_dp(net)
    for v, paths in enumerate(exact):
        c = Counter(d for d, _ in paths)
        assert counts[v] == [min(2, c[d]) for d in range(len(counts[v]))]
    expected, pairs = literal_nelp(net)
    assert is_nelp(net) == expected
    witness = collision_witness(net)
    assert (witness is None) == expected
    if witness is not None:
        valid_witness(net, witness)
    return expected, pairs


def main():
    reports = {"caterpillars": 0, "endpoint_pairs": 0, "subset_pairs": 0,
               "general_dags": 0, "positive_witnesses": 0}
    for m in range(6):
        for a in product(range(1, 5), repeat=m):
            net = caterpillar(a)
            out = net.outgoing()
            assert net.n == 2 * m + 3 and len(net.arcs) == 2 * m + 2
            indegrees = Counter(v for _, v, _ in net.arcs)
            assert all(indegrees[v] == 1 for v in range(1, net.n))
            assert all(len(es) in [0, 2] for es in out)
            expected, pairs = check_one(net)
            values = [sum(x for x, take in zip(a, bits) if take)
                      for bits in product([False, True], repeat=m)]
            collision = len(values) != len(set(values))
            assert expected == (not collision)
            assert subset_collision_bitset(a) == collision
            witness = subset_collision(a)
            assert (witness is not None) == collision
            if witness:
                s, t = witness
                assert s and t and s.isdisjoint(t)
                assert sum(a[i] for i in s) == sum(a[i] for i in t)
                reports["positive_witnesses"] += 1
            if expected:
                assert 2 ** m <= sum(a) + 1
            reports["caterpillars"] += 1
            reports["endpoint_pairs"] += pairs
            reports["subset_pairs"] += len(values) * (len(values) - 1) // 2

    rng = Random(201502)
    for case in range(120):
        n = rng.randrange(2, 8)
        arcs = {}
        for v in range(1, n):
            # Force root reachability with one incoming edge, then add extras.
            arcs[rng.randrange(v), v] = tuple(sorted(rng.sample(range(1, 6), rng.randrange(1, 3))))
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) not in arcs and rng.random() < .19:
                    arcs[u, v] = tuple(sorted(rng.sample(range(1, 6), rng.randrange(1, 3))))
        net = Network(n, tuple((u, v, w) for (u, v), w in sorted(arcs.items())))
        _, pairs = check_one(net)
        reports["general_dags"] += 1
        reports["endpoint_pairs"] += pairs

    # Large exact input checks exercise decision/witness extraction without
    # literal exponential enumeration.
    a = tuple(1 << i for i in range(18))
    assert not subset_collision_bitset(a)
    assert subset_collision_bitset(a + (sum(a),))
    print(json.dumps({"status": "passed", **reports}, indent=2))


if __name__ == "__main__":
    main()
