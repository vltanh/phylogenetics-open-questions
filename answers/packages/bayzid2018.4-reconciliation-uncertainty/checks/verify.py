"""Exact checks for posterior-marginal duplication-loss reconciliation."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def singleton(mask):
    return mask > 0 and mask & (mask - 1) == 0


def contained(a, b):
    return a & b == a


@cache
def trees(mask):
    if singleton(mask):
        return (mask.bit_length() - 1,)
    first = mask & -mask
    return tuple(
        (a, b) for x in subsets(mask) if x != mask and x & first
        for a in trees(x) for b in trees(mask ^ x)
    )


def tree_records(tree, leaf_map):
    if isinstance(tree, int):
        return 1 << leaf_map[tree], []
    a, left = tree_records(tree[0], leaf_map)
    b, right = tree_records(tree[1], leaf_map)
    return a | b, [*left, *right, (a, b)]


def copy_labels(tree):
    if isinstance(tree, int):
        yield tree
    else:
        for child in tree:
            yield from copy_labels(child)


def taxon_summary(weighted_families):
    leaf, root, interior, split = (Counter() for _ in range(4))
    for sample, leaf_map in weighted_families:
        for weight, tree in sample:
            root_mask, nodes = tree_records(tree, leaf_map)
            root[root_mask] += weight
            for copy in copy_labels(tree):
                leaf[1 << leaf_map[copy]] += weight
            for a, b in nodes:
                interior[a | b] += weight
                split[tuple(sorted((a, b)))] += weight
    return leaf, root, interior, split


def species_paths(tree, prefix=()):
    if isinstance(tree, int):
        node = 1 << tree
    else:
        node = sum(1 << x for x in copy_labels(tree))
    path = (*prefix, node)
    if isinstance(tree, int):
        return {tree: path}
    return species_paths(tree[0], path) | species_paths(tree[1], path)


def lca(path_a, path_b):
    common = []
    for a, b in zip(path_a, path_b):
        if a != b:
            break
        common.append(a)
    return tuple(common)


def direct_events(gene, species, leaf_map, stem=False):
    """Independently count losses on the unused sister edge along mapped paths."""
    paths = species_paths(species)
    children = defaultdict(set)
    for path in paths.values():
        for parent, child in zip(path, path[1:]):
            children[parent].add(child)
    duplications, losses = Counter(), Counter()

    def count_crossings(path, ancestor_depth):
        for i in range(ancestor_depth, len(path)):
            parent, surviving = path[i - 1], path[i]
            sister, = children[parent] - {surviving}
            losses[sister] += 1

    def visit(node):
        if isinstance(node, int):
            return paths[leaf_map[node]]
        left, right = map(visit, node)
        here = lca(left, right)
        duplication = here == left or here == right
        if duplication:
            duplications[here[-1]] += 1
        skip = len(here) + (not duplication)
        count_crossings(left, skip)
        count_crossings(right, skip)
        return here

    out = visit(gene)
    if stem:
        count_crossings(out, 1)
    return duplications, losses


def projected_summary(species, statistics, stem=False):
    leaf, root, nodes, split = statistics
    dupl, loss, crossing = Counter(), Counter(), Counter()

    def within(histogram, mask):
        return sum(val for x, val in histogram.items() if contained(x, mask))

    def visit(tree):
        if isinstance(tree, int):
            mask = 1 << tree
            dupl[mask] = within(nodes, mask)
        else:
            a, b = map(visit, tree)
            mask = a | b
            spec = sum(
                v for (x, y), v in split.items()
                if (contained(x, a) and contained(y, b)) or (contained(x, b) and contained(y, a))
            )
            dupl[mask] = within(nodes, mask) - within(nodes, a) - within(nodes, b) - spec
            loss[a] = crossing[b] - spec
            loss[b] = crossing[a] - spec
        crossing[mask] = within(leaf, mask) - within(nodes, mask)
        if not stem:
            crossing[mask] -= within(root, mask)
        return mask

    visit(species)
    return dupl, loss


def zeta_species(n, statistics, stem=False):
    leaf, root, nodes, split = statistics
    leaves, internal, roots = [[0] * (1 << n) for _ in range(3)]
    for arr, source in ((leaves, leaf), (internal, nodes), (roots, root)):
        for x, v in source.items():
            arr[x] += v
        for i in range(n):
            flag = 1 << i
            for x in range(1 << n):
                if x & flag:
                    arr[x] += arr[x ^ flag]
    exposure = [a - b - (0 if stem else c) for a, b, c in zip(leaves, internal, roots)]
    ternary_index = [sum(3**i for i in range(n) if mask & 1 << i)
                     for mask in range(1 << n)]
    spec = [0] * (3**n)
    for (a, b), weight in split.items():
        if not a & b:
            spec[ternary_index[a] + 2 * ternary_index[b]] += weight
            spec[ternary_index[b] + 2 * ternary_index[a]] += weight
    for i in range(n):
        span = 3**i
        for block in range(0, 3**n, 3 * span):
            for k in range(block, block + span):
                spec[k + span] += spec[k]
                spec[k + 2 * span] += spec[k]
    return exposure, lambda a, b: spec[ternary_index[a] + 2 * ternary_index[b]]


def optimum(n, stats, d, ell, stem=False, allowed=None):
    exposure, spec = zeta_species(n, stats, stem)
    base = dict.fromkeys((1 << i for i in range(n)), (0, None))
    for c in range(1, 1 << n):
        if c in base:
            continue
        scores = []
        for a in subsets(c):
            b = c ^ a
            if a >= b or a not in base or b not in base:
                continue
            if allowed is not None and (a, b) not in allowed:
                continue
            value = (base[a][0] + base[b][0] + ell * (exposure[a] + exposure[b])
                     - (d + 2 * ell) * spec(a, b))
            scores.append((value, (a, b)))
        if scores:
            base[c] = min(scores)
    root = (1 << n) - 1

    def recover(c):
        children = base[c][1]
        return tuple(map(recover, children)) if children else c.bit_length() - 1

    if root not in base:
        return None
    return base[root][0] + d * sum(stats[2].values()), recover(root)


def copy_split_table(sample, copies):
    sample = tuple((Fraction(w), gene) for w, gene in sample)
    appearances, splits = Counter(), Counter()

    def visit(gene, weight):
        if isinstance(gene, int):
            mask = 1 << gene
        else:
            a, b = sorted((visit(gene[0], weight), visit(gene[1], weight)))
            if a & b:
                raise ValueError("Each copy must occur once")
            mask = a | b
            splits[a, b] += weight
        appearances[mask] += weight
        return mask

    for weight, gene in sample:
        if weight < 0:
            raise ValueError("A sample weight must be nonnegative")
        if weight:
            if visit(gene, weight) != (1 << copies) - 1:
                raise ValueError("The sample must share one copy set")
    children = defaultdict(list)
    for (a, b), weight in splits.items():
        children[a | b].append((a, b, weight / appearances[a | b]))
    outside = Counter({(1 << copies) - 1: sum(weight for weight, _ in sample)})
    joint = Counter()
    for c in sorted(appearances, key=int.bit_count, reverse=True):
        for a, b, prob in children[c]:
            mass = outside[c] * prob
            joint[a, b] += mass
            outside[a] += mass
            outside[b] += mass
    assert outside == appearances and joint == splits
    return {c: sorted(branches) for c, branches in children.items()}, joint


def probability_of_orthology(splits, leaf_map, species, a, b):
    species_nodes = species_paths(species)
    pair = 1 << a | 1 << b
    value = 0
    for (u, v), w in splits.items():
        if pair & u and pair & v:
            masks = [set(leaf_map[i] for i in range(len(leaf_map)) if child >> i & 1)
                     for child in (u, v)]
            extremities = [
                lca_all(species_nodes[x] for x in part) for part in masks
            ]
            own = lca(*extremities)
            if all(own != side for side in extremities):
                value += w
    return value


def lca_all(paths):
    first, *rest = paths
    for tail in rest:
        first = lca(first, tail)
    return first


def cost_distribution(children, leaf_map, species, stem=False, full=None):
    paths = species_paths(species)

    @cache
    def mapping(mask):
        return lca_all(paths[leaf_map[i]] for i in range(len(leaf_map)) if mask >> i & 1)

    @cache
    def local(c):
        if singleton(c):
            return Counter({(0, 0): Fraction(1)})
        result = Counter()
        here = mapping(c)
        for a, b, prob in children[c]:
            if not prob:
                continue
            left, right = map(mapping, (a, b))
            dup = int(here == left or here == right)
            loss = len(left) + len(right) - 2 * len(here) - 2 * (1 - dup)
            for (da, la), pa in local(a).items():
                for (db, lb), pb in local(b).items():
                    result[da + db + dup, la + lb + loss] += prob * pa * pb
        return result

    root = (1 << len(leaf_map)) - 1 if full is None else full
    extra = len(mapping(root)) - 1 if stem else 0
    return Counter({(a, b + extra): m for (a, b), m in local(root).items()})


def mean_score(d, l, d_weight, l_weight):
    return d_weight * sum(d.values()) + l_weight * sum(l.values())


def check_mass_and_dp():
    leaf_maps = [(0, 1, 2, 3), (0, 0, 2, 3), (1, 1, 1, 4), (1, 4, 1, 2)]
    for leaf_map in leaf_maps:
        copies = len(leaf_map)
        sample = tuple((Fraction(i + 1, 120), t) for i, t in enumerate(trees(15)))
        assert sum(weight for weight, _ in sample) == 1
        stats = taxon_summary([(sample, leaf_map)])
        children, joint = copy_split_table(sample, copies)
        for host in trees(31):
            for stem in (False, True):
                for weight, gt in sample:
                    single = taxon_summary([(((1, gt),), leaf_map)])
                    assert direct_events(gt, host, leaf_map, stem) == projected_summary(host, single, stem)
                local = projected_summary(host, stats, stem)
                distribution = cost_distribution(children, leaf_map, host, stem)
                assert sum(distribution.values()) == 1
                for coordinate in (0, 1):
                    moment = sum(x[coordinate] * w for x, w in distribution.items())
                    assert moment == sum(local[coordinate].values())
            paths = species_paths(host)
            for a, b in combinations(range(copies), 2):
                # Direct original-sample orthology after finding the separating event.
                def separating(g):
                    assert not isinstance(g, int)
                    masks = [tree_records(x, tuple(range(copies)))[0] for x in g]
                    if all(m & (1 << a | 1 << b) for m in masks):
                        return g
                    k = 0 if masks[0] & (1 << a) else 1
                    return separating(g[k])

                observed = 0
                for weight, gt in sample:
                    u, v = separating(gt)
                    left = lca_all(paths[i] for i in paths if tree_records(u, leaf_map)[0] >> i & 1)
                    right = lca_all(paths[i] for i in paths if tree_records(v, leaf_map)[0] >> i & 1)
                    if lca(left, right) not in (left, right):
                        observed += weight
                assert observed == probability_of_orthology(joint, leaf_map, host, a, b)
        for stem in (False, True):
            for d, ell in ((0, 1), (1, 1), (3, 2), (1, 0)):
                best, host = optimum(5, stats, d, ell, stem)
                assert best == min(mean_score(*projected_summary(t, stats, stem), d, ell) for t in trees(31))
                assert best == mean_score(*projected_summary(host, stats, stem), d, ell)
                allowed = set(tuple(sorted(x)) for x in tree_records(host, tuple(range(5)))[1])
                assert optimum(5, stats, d, ell, stem, allowed)[0] == best
                assert optimum(5, stats, d, ell, stem, set()) is None


def check_variance():
    a, b, c, d = ((0, 1), 2), ((0, 2), 1), ((3, 4), 5), ((3, 5), 4)
    host = (a, c)
    identity = tuple(range(6))
    corr = ((Fraction(1, 2), (a, c)), (Fraction(1, 2), (b, d)))
    anti = ((Fraction(1, 2), (a, d)), (Fraction(1, 2), (b, c)))
    ccd, freq = copy_split_table(corr, 6)
    assert (ccd, freq) == copy_split_table(anti, 6)
    assert taxon_summary([(corr, identity)]) == taxon_summary([(anti, identity)])
    law = cost_distribution(ccd, identity, host)
    assert law == {(0, 0): Fraction(1, 4), (1, 3): Fraction(1, 2), (2, 6): Fraction(1, 4)}
    for sample, expected in ((corr, 16), (anti, 0)):
        variance = 0
        mean = 0
        for weight, gt in sample:
            cost = sum(sum(v.values()) for v in direct_events(gt, host, identity))
            variance += weight * (cost - 4)**2
            mean += weight * cost
        assert variance == expected and mean == 4
    assert sum(weight * (sum(event) - 4)**2 for event, weight in law.items()) == 8
    independent = tuple((Fraction(1, 4), (x, y)) for x in (a, b) for y in (c, d))
    for sample, target in ((corr, Fraction(2, 3)), (anti, Fraction(1, 3)),
                           (independent, Fraction(1, 2))):
        weighted = [(w * Fraction(2 if x == a else 1, 3), y) for w, (x, y) in sample]
        assert sum(w for w, y in weighted if y == c) / sum(w for w, y in weighted) == target


def check_variable_support():
    host = ((0, 1), 2)
    labels = (0, 1, 2)
    left, right = [((1, x),) for x in (0, 2)]
    stats = [taxon_summary([(law, labels)]) for law in (left, right)]
    assert not stats[0][-1] and not stats[1][-1]
    for stem in (False, True):
        costs = [mean_score(*projected_summary(host, x, stem), 1, 1) for x in stats]
        assert costs == ([2, 1] if stem else [0, 0])
    sample = ((Fraction(1, 3), 2), (Fraction(2, 3), (0, 1)))
    mixed = taxon_summary([(sample, labels)])
    for stem in (False, True):
        score = sum(w * mean_score(*direct_events(g, host, labels, stem), 1, 1)
                    for w, g in sample)
        assert score == mean_score(*projected_summary(host, mixed, stem), 1, 1)
    tree = ((0, 1), 2)
    sparse, _ = copy_split_table(((1, tree),), 3)
    sparse[7].append((1, 6, 0))
    assert cost_distribution(sparse, labels, host) == {(0, 0): 1}
    assert copy_split_table(((1, tree), (0, ((0, 2), 1))), 3) == copy_split_table(((1, tree),), 3)


if __name__ == "__main__":
    check_mass_and_dp()
    check_variance()
    check_variable_support()
    print("Reconciliation counts, orthology, constrained optima and cost distributions agree.")
