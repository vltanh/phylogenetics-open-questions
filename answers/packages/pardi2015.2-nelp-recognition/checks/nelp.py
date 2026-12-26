"""Exact positive-integer NELP checks, with explicit collision witnesses.

The general algorithm uses a single topological pass from the root.  Its dense
tables contain saturated multiplicities, not merely reachable lengths.  No
third-party packages are required.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class Network:
    # Vertex numbers are in topological order. All vertices are root-reachable.
    n: int
    arcs: tuple  # (tail, head, tuple of distinct positive integer lengths)
    root: int = 0

    def validate(self):
        assert self.n > 0 and self.root == 0
        seen = set()
        indegree = [0] * self.n
        out = [[] for _ in range(self.n)]
        reachable = {0}
        for u, v, lengths in self.arcs:
            assert 0 <= u < v < self.n
            assert (u, v) not in seen
            seen.add((u, v))
            assert lengths and len(lengths) == len(set(lengths))
            assert all(isinstance(w, int) and w > 0 for w in lengths)
            indegree[v] += 1
            out[u].append(v)
        for u in range(self.n):
            if u in reachable:
                reachable.update(out[u])
        assert reachable == set(range(self.n))
        assert indegree[0] == 0 and all(indegree[v] for v in range(1, self.n))

    def outgoing(self):
        out = [[] for _ in range(self.n)]
        for u, v, weights in self.arcs:
            out[u].append((v, weights))
        return out


def caterpillar(increments):
    """Binary caterpillar topology; spine options {1, 1+a_i}.

    Spine vertices are 0,...,m. Private leaves are m+1,...,2m and
    terminal leaves 2m+1,2m+2. Every nonleaf has outdegree exactly two.
    """
    a = tuple(increments)
    assert all(isinstance(x, int) and x > 0 for x in a)
    m = len(a)
    arcs = []
    for i, x in enumerate(a):
        arcs.append((i, i + 1, (1, 1 + x)))
        arcs.append((i, m + 1 + i, (1,)))
    arcs.extend([(m, 2 * m + 1, (1,)), (m, 2 * m + 2, (1,))])
    net = Network(2 * m + 3, tuple(arcs))
    net.validate()
    return net


def longest_root_distances(net):
    net.validate()
    out = net.outgoing()
    longest = [0] * net.n
    for u in range(net.n):
        for v, weights in out[u]:
            longest[v] = max(longest[v], longest[u] + max(weights))
    return longest


def capped_dp(net):
    """Return c[v][d] = min(2, number of weighted root-to-v paths of length d).

    Time O(sum_v (L_v+1) + sum_(u,v,w) (L_u+1)), space
    O(sum_v (L_v+1)), where L_v is the longest weighted root-to-v path
    length. The first term includes zero-initializing the dense tables.
    No path enumeration.
    """
    longest = longest_root_distances(net)
    out = net.outgoing()
    counts = [[0] * (L + 1) for L in longest]
    counts[0][0] = 1
    for u in range(net.n):
        for v, weights in out[u]:
            for w in weights:
                for d, multiplicity in enumerate(counts[u]):
                    if multiplicity:
                        counts[v][d + w] = min(2, counts[v][d + w] + multiplicity)
    return counts


def is_nelp(net):
    return all(2 not in row for row in capped_dp(net))


def collision_witness(net):
    """Return two distinct equal-length root paths, or None.

    Each path is a tuple of (tail, head, chosen length). The DP stores one
    predecessor per attained sum and exits at the first duplicate.
    """
    net.validate()
    out = net.outgoing()
    predecessor = [{} for _ in range(net.n)]
    predecessor[0][0] = None

    def restore(v, d):
        answer = []
        while v != 0:
            u, old_d, w = predecessor[v][d]
            answer.append((u, v, w))
            v, d = u, old_d
        return tuple(reversed(answer))

    for u in range(net.n):
        for v, weights in out[u]:
            for w in weights:
                for d in predecessor[u]:
                    new_d = d + w
                    if new_d in predecessor[v]:
                        first = restore(v, new_d)
                        second = restore(u, d) + ((u, v, w),)
                        assert first != second
                        return first, second
                    predecessor[v][new_d] = (u, d, w)
    return None


def subset_collision(increments):
    """Classical subset-sum DP, returning two distinct equal-sum index sets.

    Decision can instead use the bitset implementation below. This version
    records witnesses; subtraction of their common indices makes them disjoint.
    """
    a = tuple(increments)
    assert all(x > 0 for x in a)
    reached = {0: frozenset()}
    for i, x in enumerate(a):
        additions = {d + x: s | {i} for d, s in reached.items()}
        common = reached.keys() & additions.keys()
        if common:
            d = min(common)
            s, t = reached[d], additions[d]
            return s - t, t - s
        reached.update(additions)
    return None


def subset_collision_bitset(increments):
    """Decision-only classical pseudopolynomial DP, using Python integer bits."""
    reached = 1
    for x in increments:
        assert x > 0
        shifted = reached << x
        if reached & shifted:
            return True
        reached |= shifted
    return False


if __name__ == "__main__":
    for a in [(1, 2, 3), (1, 2, 4), (2, 3, 7, 11)]:
        net = caterpillar(a)
        print({"increments": a, "nelp": is_nelp(net),
               "subsets": subset_collision(a), "paths": collision_witness(net)})
