"""Compare the polynomial recognition test to direct graph enumeration."""
from itertools import combinations, product

from temporal import order, paths, recognize, count


def brute(rows):
    data = order(rows)
    if data is None:
        return set()
    nodes, cover, _, _ = data
    below = paths(nodes, cover)
    extra = [(a, b) for a in nodes for b in below[a] if b != a and (a, b) not in cover]
    family = set()
    for mask in range(1 << len(extra)):
        arcs = cover | {edge for i, edge in enumerate(extra) if mask >> i & 1}
        h = {b for b in nodes if sum(y == b for x, y in arcs) > 1}
        if any(sum(x == v for x, _ in arcs) == 1 for v in nodes - h):
            continue
        if any(out and out <= h for v in nodes if (out := {y for x, y in arcs if x == v})):
            continue
        # Relax the time inequalities, including the reverse bound at every hybrid.
        t = dict.fromkeys(nodes, 0)
        for _ in nodes:
            for x, y in arcs:
                if y in h:
                    t[x] = t[y] = max(t[x], t[y])
                else:
                    t[y] = max(t[y], t[x] + 1)
        if all((t[x] == t[y] if y in h else t[x] < t[y]) for x, y in arcs):
            family.add(frozenset(arcs))
    return family


def check(rows):
    actual = brute(rows)
    seen = recognize(rows)
    assert len(seen) == min(2, len(actual)), rows
    assert len({frozenset(e) for e in seen}) == len(seen)
    assert all(frozenset(e) in actual for e in seen)
    assert count(rows) == len(actual), rows


def main():
    for n in range(1, 4):
        labels = list(range(n))
        choices = [set(j) for k in range(1, n + 1) for j in combinations(labels, k)]
        for k in range(4):
            for add in product(choices, repeat=k):
                check([{i} for i in labels] + [set(labels)] + list(add))
    witness = ["xyzw", "xzw", "yzw", "zw", "w", "x", "y", "z", "w"]
    check(witness)
    assert count(witness) == 3
    check(["xyzw", "xzw", "yzw", "zw", "x", "y", "z", "w"])
    assert count(["xyzw", "xzw", "yzw", "zw", "x", "y", "z", "w"]) == 7
    assert recognize([["a"], ["b"]]) == []
    assert recognize([["a", "b"], ["b"]]) == []
    print("Realization counts and witnesses agree with independent arc enumeration.")


if __name__ == "__main__":
    main()
