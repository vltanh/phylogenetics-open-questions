"""Independent enumeration by compatible global edge splits and direct restriction."""
from collections import Counter
from itertools import combinations
import random
from math import comb

from spines import spine_counts

from consensus import names, parent_counts


def all_parents(n):
    """Enumerate all laminar families, adjoining at most one copy of each split."""
    all_taxa = (1 << n) - 1
    splits = [s for s in range(2, all_taxa, 2) if 1 < s.bit_count() < n-1]
    families = [()]
    for s in splits:
        families.extend(t + (s,) for t in tuple(families)
                        if all((s & a) in (0, s, a) for a in t))
    return families


def requirements(node, code):
    """Each source edge demands its own split somewhere in the restriction."""
    edges = []

    def visit(child):
        if isinstance(child, str):
            return 1 << code[child]
        mask = 0
        for branch in child:
            part = visit(branch)
            edges.append(part)
            mask |= part
        return mask

    total = visit(node)
    return [(s, total ^ s) for s in edges if min(s.bit_count(), (total ^ s).bit_count()) > 1]


def source_from_splits(t, scope):
    """Nested arrays recovered from a restricted split family, rooted at a vertex."""
    labels = [i for i in range(scope.bit_length()) if scope >> i & 1]
    if len(labels) == 1:
        return str(labels[0])
    if len(labels) == 2:
        return list(map(str, labels))
    anchor = 1 << labels[0]
    rest = scope ^ anchor
    allowed = {rest, *(1 << i for i in labels[1:])}
    for s in t:
        part = s & scope
        if part & anchor:
            part = scope ^ part
        if part:
            allowed.add(part)

    def subtree(s):
        if s.bit_count() == 1:
            return str(s.bit_length()-1)
        children = [x for x in allowed if x != s and x & s == x
                    and not any(x != y != s and x & y == x and y & s == y for y in allowed)]
        return [subtree(x) for x in sorted(children)]

    return [str(labels[0]), *subtree(rest)]


def test(trees, cache):
    taxa = sorted({v for tree in trees for v in names(tree)})
    n = len(taxa)
    code = {name: i for i, name in enumerate(taxa)}
    required = [rule for tree in trees for rule in requirements(tree, code)]
    if n not in cache:
        cache[n] = all_parents(n)
    valid = [t for t in cache[n] if all(
        any((e & (a | b)) in (a, b) for e in t) for a, b in required)]
    outputs = []
    for binary in [False, True]:
        selected = [t for t in valid if not binary or len(t) == max(0, n - 3)]
        splits = Counter(s for t in selected for s in t)
        _, actual, support, _ = parent_counts(trees, binary)
        assert actual == len(selected) and support == splits, (trees, actual, len(selected))
        outputs.append({s for s, count in splits.items() if 2*count > actual})
    return outputs


def verify_spines():
    def caterpillar(leaves):
        branch = "z"
        for leaf in reversed(leaves[1:]):
            branch = [leaf, branch]
        return ["0", leaves[0], branch]

    for binary in (False, True):
        for m in range(1, 7):
            for n in range(1, 7):
                a = [f"a{i}" for i in range(m)]
                b = [f"b{i}" for i in range(n)]
                taxa, count, support, _ = parent_counts([caterpillar(a), caterpillar(b)], binary)
                full = (1 << len(taxa)) - 1
                total, spine, cherries = spine_counts(m, n, binary)

                def side(labels):
                    return sum(1 << taxa.index(v) for v in labels)

                expected = {full ^ side(["0", *a[:i], *b[:j]]): v
                            for (i,j), v in spine.items()}
                expected.update({side([a[i-1], b[j-1]]): v for (i,j), v in cherries.items()})
                assert count == total == sum(comb(m,k)*comb(n,k)*(2 if binary else 3)**k
                                              for k in range(min(m,n)+1))
                assert support == expected
    print("Both spine modes and every split checked on 36 size pairs.")


def main():
    verify_spines()
    originals = [[["0","1",["2","3"]]], [["0","1",["2","3"]], ["0","2",["1","3"]]],
                 [["0","1",["2","3"]],["0","2",["3","4"]]]]
    for group in originals:
        labels = sorted({x for g in group for x in names(g)})
        markers = [["a","b",[labels[0], other]] for other in labels[1:]]
        for mode in [False, True]:
            _, initial, _, _ = parent_counts(group, mode)
            extended_labels, count, supp, _ = parent_counts([*group,*markers], mode)
            split = sum(1 << extended_labels.index(v) for v in ("a","b"))
            assert bool(initial) == bool(count)
            assert supp.get(split, 0) == count
    figure_one = [["1","2",["4","5"]], ["3","4",["1","6"]], ["5","6",["2","3"]]]
    _, count, support, _ = parent_counts(figure_one)
    assert count == 2 and len(support) == 6 and all(k == 1 for k in support.values())
    three_quartets = [["1","3",["2","4"]], ["0","5",["2","6"]], ["1","2",["3","5"]]]
    for mode, total, freq in [(False, 46, 22), (True, 25, 13)]:
        labels, count, support, _ = parent_counts(three_quartets, mode)
        split = (1 << labels.index("2")) | (1 << labels.index("4"))
        assert (count, support[split]) == (total, freq)
    rng = random.Random(615)
    cache = {}
    cases = 0
    changed = None
    for n in range(3, 8):
        all_taxa = (1 << n) - 1
        families = all_parents(n)
        cache[n] = families
        # Every single-source and every two-source quartet constraint up to n=6.
        from_quartets = []
        for q in combinations(range(n), 4):
            a, b, c, d = map(str, q)
            from_quartets.extend([[a, b, [c,d]], [a, c, [b,d]], [a, d, [b,c]]])
        if n <= 6:
            for group in [*[(t,) for t in from_quartets], *combinations(from_quartets, 2)]:
                test([*group, list(map(str, range(n)))], cache)
                cases += 1
        for _ in range(50):
            source = rng.choice(families)
            trees = [list(map(str, range(n)))]
            for _ in range(rng.randint(1, 5)):
                mask = rng.randrange(1, all_taxa+1)
                trees.append(source_from_splits(source if rng.random() < 0.8 else rng.choice(families), mask))
            ma, mb = test(trees, cache)
            if ma != mb and changed is None:
                changed = trees
            cases += 1
        for t in families if n <= 5 else rng.sample(families, 10):
            test([source_from_splits(t, all_taxa)], cache)
            cases += 1
    print(f"{cases} input profiles checked against every unrooted topology in each mode.")
    if changed:
        print(f"First majority discrepancy for these profiles: {changed}")
    else:
        print("No majority discrepancy in this suite.")


if __name__ == "__main__":
    main()
