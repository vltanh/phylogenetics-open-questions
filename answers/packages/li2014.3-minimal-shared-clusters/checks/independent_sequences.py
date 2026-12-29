"""Independent literal-tree audit for the common soft-cluster reduction.

Enumerates actual rooted trees, derives allowed subsets from their hard
clusters, checks the child-incidence graph algorithm, and compares every
minimal-step execution with an unrestricted longest contraction sequence.
"""

from __future__ import annotations

import json
import random
from functools import lru_cache
from itertools import combinations, product


@lru_cache(None)
def partitions(mask: int) -> tuple[tuple[int, ...], ...]:
    if not mask:
        return ((),)
    first = mask & -mask
    rest = mask ^ first
    answer = []
    sub = rest
    while True:
        block = first | sub
        answer.extend((block,) + tail for tail in partitions(rest ^ sub))
        if not sub:
            break
        sub = (sub - 1) & rest
    return tuple(answer)


@lru_cache(None)
def trees(mask: int) -> tuple[frozenset[int], ...]:
    if mask.bit_count() == 1:
        return (frozenset(),)
    answer = []
    for blocks in partitions(mask):
        if len(blocks) < 2:
            continue
        for children in product(*(trees(block) for block in blocks)):
            answer.append(frozenset({mask}).union(*children))
    assert len(set(answer)) == len(answer)
    return tuple(answer)


def compatible(a: int, b: int) -> bool:
    return (a & b) in (0, a, b)


def child_sets(hierarchy: frozenset[int], n: int) -> dict[int, tuple[int, ...]]:
    all_nodes = hierarchy | frozenset(1 << i for i in range(n))
    result = {}
    for parent in hierarchy:
        below = [x for x in all_nodes if x != parent and x & parent == x]
        children = tuple(
            x for x in below if not any(x != y and x & y == x for y in below)
        )
        assert sum(x.bit_count() for x in children) == parent.bit_count()
        result[parent] = children
    return result


def incidence_family(left, right) -> set[int]:
    """All unions obtained from valid components of literal child intersections."""
    answer = set()
    for ls in left.values():
        for rs in right.values():
            vertices = [(0, i) for i in range(len(ls))] + [
                (1, j) for j in range(len(rs))
            ]
            adj = {v: set() for v in vertices}
            for i, a in enumerate(ls):
                for j, b in enumerate(rs):
                    if a & b:
                        adj[0, i].add((1, j))
                        adj[1, j].add((0, i))
            unseen = set(vertices)
            atoms = []
            while unseen:
                start = min(unseen)
                reached, todo = {start}, [start]
                while todo:
                    v = todo.pop()
                    for w in adj[v] - reached:
                        reached.add(w)
                        todo.append(w)
                unseen -= reached
                lu = ru = 0
                for side, index in reached:
                    if side == 0:
                        lu |= ls[index]
                    else:
                        ru |= rs[index]
                if lu == ru and lu:
                    atoms.append(lu)
            unions = {0}
            for atom in atoms:
                unions |= {u | atom for u in tuple(unions)}
            answer |= {u for u in unions if u.bit_count() >= 2}
    return answer


def contraction_audit(allowed: frozenset[int], n: int) -> dict[str, int]:
    """State blocks are original-leaf sets, preserving all quotient semantics."""
    states = minimal_steps = diamonds = 0

    @lru_cache(None)
    def choices(state: tuple[int, ...]):
        out = []
        for bits in range(1, 1 << len(state)):
            if bits.bit_count() < 2:
                continue
            union = 0
            other = []
            for i, block in enumerate(state):
                if bits >> i & 1:
                    union |= block
                else:
                    other.append(block)
            if union in allowed:
                out.append((bits, union, tuple(sorted(other + [union]))))
        return tuple(out)

    @lru_cache(None)
    def minimal(state):
        cs = choices(state)
        return tuple(
            c for c in cs if not any(d[0] != c[0] and d[0] & c[0] == d[0] for d in cs)
        )

    @lru_cache(None)
    def longest(state):
        nonlocal states, minimal_steps, diamonds
        states += 1
        cs = choices(state)
        if not cs:
            assert len(state) == 1
            return 0
        optimum = 1 + max(longest(c[2]) for c in cs)
        ms = minimal(state)
        for c in ms:
            assert 1 + longest(c[2]) == optimum
            minimal_steps += 1
        # Check local commuting diamonds in actual partition states.
        for a, b in combinations(ms, 2):
            if not a[0] & b[0]:
                after_a = [c for c in minimal(a[2]) if c[1] == b[1]]
                after_b = [c for c in minimal(b[2]) if c[1] == a[1]]
            else:
                assert a[0].bit_count() == b[0].bit_count() == 2
                union = a[1] | b[1]
                after_a = [c for c in minimal(a[2]) if c[1] == union]
                after_b = [c for c in minimal(b[2]) if c[1] == union]
            assert len(after_a) == len(after_b) == 1
            assert after_a[0][2] == after_b[0][2]
            diamonds += 1
        return optimum

    initial = tuple(1 << i for i in range(n))
    length = longest(initial)
    assert length <= n - 1
    return {
        "states": states,
        "minimal_choices": minimal_steps,
        "diamonds": diamonds,
        "longest_length": length,
    }


def main() -> None:
    rng = random.Random(20261129)
    totals = {
        "tree_pairs": 0,
        "distinct_common_families": 0,
        "partition_states": 0,
        "minimal_choices": 0,
        "diamonds": 0,
    }
    sizes = []
    for n in range(2, 7):
        full = (1 << n) - 1
        ts = trees(full)
        children = [child_sets(t, n) for t in ts]
        pairs = (
            list(combinations(range(len(ts)), 2)) + [(i, i) for i in range(len(ts))]
            if n <= 5
            else [(rng.randrange(len(ts)), rng.randrange(len(ts))) for _ in range(1000)]
        )
        families = set()
        counts = {
            "tree_pairs": 0,
            "distinct_common_families": 0,
            "partition_states": 0,
            "minimal_choices": 0,
            "diamonds": 0,
        }
        for i, j in pairs:
            hard = ts[i] | ts[j]
            allowed = frozenset(
                a for a in range(1, full + 1) if all(compatible(a, b) for b in hard)
            )
            nontrivial = {a for a in allowed if a.bit_count() >= 2}
            assert incidence_family(children[i], children[j]) == nontrivial
            families.add(allowed)
            counts["tree_pairs"] += 1
        counts["distinct_common_families"] = len(families)
        for family in families:
            checked = contraction_audit(family, n)
            counts["partition_states"] += checked["states"]
            counts["minimal_choices"] += checked["minimal_choices"]
            counts["diamonds"] += checked["diamonds"]
        for key in totals:
            totals[key] += counts[key]
        sizes.append(
            {
                "leaves": n,
                "literal_rooted_trees": len(ts),
                "sampling": "all unordered pairs with repetition"
                if n <= 5
                else "1000 seeded pairs",
                **counts,
            }
        )
    print(json.dumps({"status": "passed", "totals": totals, "sizes": sizes}, indent=2))


if __name__ == "__main__":
    main()
