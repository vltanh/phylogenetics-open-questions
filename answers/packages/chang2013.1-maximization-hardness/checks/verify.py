#!/usr/bin/env python3
"""Independent checks on actual binary trees; no Lean execution.

LCA reconciliation uses all actual tree nodes. RF uses literal tree pruning,
unary suppression, and symmetric differences of cluster sets. Neither score
uses the mismatch formula being checked.
"""
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    first, rest = labels[0], labels[1:]
    result = []
    for k in range(len(rest)):
        for left_rest in combinations(rest, k):
            left = (first,) + left_rest
            right = tuple(x for x in rest if x not in left_rest)
            for a in trees(left):
                for b in trees(right):
                    result.append((a, b))
    return tuple(result)


def taxa(t):
    return frozenset((t,)) if isinstance(t, int) else taxa(t[0]) | taxa(t[1])


def clusters(t):
    if isinstance(t, int):
        return {taxa(t)}
    return clusters(t[0]) | clusters(t[1]) | {taxa(t)}


def prune(t, labels):
    if isinstance(t, int):
        return t if t in labels else None
    a, b = prune(t[0], labels), prune(t[1], labels)
    if a is None:
        return b
    if b is None:
        return a
    return (a, b)


def node_clusters(t, address=()):
    result = {address: taxa(t)}
    if not isinstance(t, int):
        result.update(node_clusters(t[0], address + (0,)))
        result.update(node_clusters(t[1], address + (1,)))
    return result


def reconciled_duplication(g, s):
    ns = node_clusters(s)
    ng = node_clusters(g)
    mapping = {p: max((q for q, B in ns.items() if A <= B), key=len)
               for p, A in ng.items()}
    return sum(mapping[p] in (mapping[p + (0,)], mapping[p + (1,)])
               for p in ng if p + (0,) in ng)


def rf(g, s):
    return len(clusters(g) ^ clusters(prune(s, taxa(g))))


def resolutions(q):
    a, b, c = q
    return (((a, b), c), ((a, c), b), ((b, c), a))


def main():
    tree_count = local_count = threshold_count = 0
    for n in range(3, 7):
        triples = list(combinations(range(n), 3))
        for t in trees(tuple(range(n))):
            tree_count += 1
            source_count = dup_total = rf_total = 0
            for i, q in enumerate(triples):
                candidates = resolutions(q)
                target = prune(t, frozenset(q))
                agreement = [clusters(g) == clusters(target) for g in candidates]
                assert sum(agreement) == 1
                ds = [reconciled_duplication(g, t) for g in candidates]
                rs = [rf(g, t) for g in candidates]
                for r in range(3):
                    assert ds[r] == 1 - int(agreement[r])
                    assert rs[r] == 2 * ds[r]
                    other = [j for j in range(3) if j != r]
                    assert sum(ds[j] for j in other) == 1 + int(agreement[r])
                    assert sum(rs[j] for j in other) == 2 + 2 * int(agreement[r])
                    local_count += 1
                chosen = i % 3
                source_count += int(agreement[chosen])
                dup_total += sum(ds[j] for j in range(3) if j != chosen)
                rf_total += sum(rs[j] for j in range(3) if j != chosen)
            m = len(triples)
            assert dup_total == m + source_count
            assert rf_total == 2 * (m + source_count)
            for k in range(m + 2):
                assert (dup_total >= m + k) == (source_count >= k)
                assert (rf_total >= 2 * (m + k)) == (source_count >= k)
                threshold_count += 1
    print(f"PASS: {tree_count} actual binary trees; {local_count} local LCA/RF identities; "
          f"{threshold_count} decision thresholds (taxa 3 through 6).")
    print("These finite checks do not certify the uncompiled Lean drafts or mathematical novelty.")


if __name__ == '__main__':
    main()
