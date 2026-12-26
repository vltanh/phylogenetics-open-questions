"""Cross-check the incidence algorithm against suppressed rooted trees, Python 3.10+."""
from functools import cache
from itertools import combinations
from random import Random


def partitions(leaves):
    if not leaves:
        yield ()
        return
    first, *others = leaves
    for part in partitions(others):
        yield ((first,), *part)
        for j in range(len(part)):
            yield (*part[:j], (first, *part[j]), *part[j + 1:])


@cache
def phylogenies(leaves):
    from itertools import product
    if len(leaves) == 1:
        return (leaves[0],)
    return tuple(shape for part in partitions(leaves) if len(part) >= 2
                 for shape in product(*(phylogenies(tuple(group)) for group in part)))


@cache
def restricted(tree, mask):
    if isinstance(tree, int):
        return tree if mask >> tree & 1 else None
    children = tuple(s for child in tree if (s := restricted(child, mask)) is not None)
    if len(children) < 2:
        return children[0] if children else None
    return children


@cache
def cherries(tree):
    if isinstance(tree, int) or tree is None:
        return ()
    leaves = tuple(c for c in tree if isinstance(c, int))
    return tuple((x, y) for x in leaves for y in leaves if x != y) + tuple(
        edge for c in tree for edge in cherries(c))


@cache
def sequences(tree, mask):
    if isinstance(tree, int):
        return ((),)
    return tuple(((x, y), *tail) for x, y in cherries(tree)
                 for tail in sequences(restricted(tree, mask ^ (1 << x)), mask ^ (1 << x)))


def runs(tree, sequence, target):
    for x, y in sequence:
        if (x, y) in cherries(restricted(tree, target)):
            target &= ~(1 << x)
    return target.bit_count() == 1


def clades(tree):
    if isinstance(tree, int):
        return 1 << tree, []
    children = [clades(c) for c in tree]
    mask = sum(c[0] for c in children)
    return mask, [mask] + [clade for _, sub in children for clade in sub]


def greedy(clade_rows, live, demand):
    while live.bit_count() > 1:
        constraints = [r for r in clade_rows if (r & live).bit_count() >= 2]
        requests = [r for r in demand if (r & live).bit_count() >= 2]
        labels = [1 << x for x in range(live.bit_length()) if (1 << x) & live]
        victim = next((x for x in labels for y in labels if x != y
                       and all(bool(x & r) == bool(y & r) for r in constraints)
                       and all(not (x & r) or y & r for r in requests)), 0)
        if not victim:
            return False
        live ^= victim
    return True


def all_submask_sets(rows):
    return [[r for i, r in enumerate(rows) if mask >> i & 1] for mask in range(1 << len(rows))]


def verify_small():
    rng = Random(87)
    cases = trees_checked = sequence_count = 0
    star_minima = {}
    for n in (2, 3, 4, 5):
        trees = phylogenies(tuple(range(n)))
        if n == 5:
            trees = (trees[0], *rng.sample(trees[1:], 19))
        for tree in trees:
            trees_checked += 1
            all_labels, hierarchy = clades(tree)
            targets = [s for s in range(1 << n) if s.bit_count() >= 2]
            seq = sequences(tree, all_labels)
            sequence_count += len(seq)
            cover_masks = {sum(1 << i for i, r in enumerate(targets) if runs(tree, s, r))
                           for s in seq}
            families = all_submask_sets(targets) if n < 5 else [
                rng.sample(targets, rng.randrange(len(targets) + 1)) for _ in range(250)]
            feasible = []
            for family in families:
                code = sum(1 << targets.index(r) for r in family)
                actual = any(mask & code == code for mask in cover_masks)
                if greedy(hierarchy, all_labels, family) != actual:
                    raise AssertionError((tree, family))
                feasible.append(actual)
                cases += 1
            if n < 5:
                # Greedy-block partition recurrence, compared with genuine sequence covers.
                opt = [0] * len(feasible)
                direct = [0] * len(feasible)
                for m in range(1, len(feasible)):
                    direct[m] = 1 + min(direct[m & ~c] for c in cover_masks if c & m)
                    pivot = m & -m
                    q = m
                    best = n * n
                    while q:
                        if q & pivot and feasible[q]:
                            best = min(best, 1 + opt[m ^ q])
                        q = (q - 1) & m
                    opt[m] = best
                assert opt == direct
                if all(isinstance(child, int) for child in tree):
                    star_minima[n] = opt[-1]
    assert star_minima == {2: 1, 3: 2, 4: 2}
    print(f"{trees_checked} rooted phylogenies, {sequence_count} full sequences, "
          f"{cases} joint families; all oracle checks passed. Star minima {star_minima}.")


if __name__ == "__main__":
    verify_small()
