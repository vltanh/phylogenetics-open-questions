"""Direct integer reference check for Lemma 1, independent of the score transform."""

import argparse
from functools import cache
from itertools import combinations
from math import prod


@cache
def rooted_shapes(size):
    if size == 1:
        return ((),)
    result = []
    for left_size in range(1, size // 2 + 1):
        right_size = size - left_size
        for i, left in enumerate(rooted_shapes(left_size)):
            for j, right in enumerate(rooted_shapes(right_size)):
                if left_size < right_size or i <= j:
                    result.append((left, right))
    return tuple(result)


def tree_splits(size, shape):
    """Adjoin taxon zero to the root of a full rooted binary shape."""
    next_leaf = 1
    all_splits = set()
    full = (1 << size) - 1

    def descend(subtree):
        nonlocal next_leaf
        if not subtree:
            side = 1 << next_leaf
            next_leaf += 1
        else:
            left = descend(subtree[0])
            right = descend(subtree[1])
            side = left | right
        all_splits.add(side)
        all_splits.add(full ^ side)
        return side

    assert descend(shape) == full - 1
    return all_splits


def quartet_pairs(size, splits):
    """Every four leaves give exactly one pair mask up to complement."""
    for taxa in combinations(range(size), 4):
        support = sum(1 << taxon for taxon in taxa)
        pairs = {
            split & support
            for split in splits
            if (split & support).bit_count() == 2
        }
        assert len(pairs) == 2
        pair = min(pairs)
        assert pairs == {pair, support ^ pair}
        yield taxa, support, pair


def mass_vectors(length, extra):
    if length == 1:
        yield (1 + extra,)
        return
    for first in range(extra + 1):
        for rest in mass_vectors(length - 1, extra - first):
            yield (1 + first,) + rest


def cut_scores(size, quartets, mass):
    masks = list(range(1 << size))
    satisfied = [0] * len(masks)
    violated = [0] * len(masks)
    for taxa, support, pair in quartets:
        weight = prod(mass[taxon] for taxon in taxa)
        other_pair = support ^ pair
        for side in masks:
            intersection = side & support
            if intersection in (pair, other_pair):
                satisfied[side] += weight
            elif intersection.bit_count() == 2:
                violated[side] += weight
    return [(sat - vio, sat) for sat, vio in zip(satisfied, violated)]


def stalled_pass(start, scores, eligible):
    """Return a legal terminal pass with no positive prefix, if any."""
    start_value = scores[start][0]

    @cache
    def search(locked):
        side = start ^ locked
        legal = [(bit, after) for bit, after in eligible[side] if not (locked & bit)]
        if not legal:
            return ()
        best = max(scores[after] for _, after in legal)
        if best[0] > start_value:
            return None
        for bit, after in legal:
            if scores[after] == best:
                tail = search(locked | bit)
                if tail is not None:
                    return (bit.bit_length() - 1,) + tail
        return None

    result = search(0)
    search.cache_clear()
    return result


def is_candidate(size, mass, scores):
    """Test every possible last dummy against direct pair scores."""
    return all(v == 1 for v in mass) or any(
        all(scores[(1 << d) | (1 << x)][0]
            <= mass[x] * (sum(mass) - value - mass[x]) * (value * (value - 1) // 2)
            for x in range(size) if x != d)
        for d, value in enumerate(mass) if value > 1
    )


def okay(size, shape, extra_limit, unit_root):
    full = (1 << size) - 1
    splits = tree_splits(size, shape)
    quartets = list(quartet_pairs(size, splits))
    feasible = {side for side in range(full + 1) if 2 <= side.bit_count() <= size - 2}
    # Only consider a cut once, identifying its two orientations.
    bad = sorted(side for side in feasible - splits if side & 1)
    eligible = {
        side: [
            (1 << taxon, after)
            for taxon in range(size)
            if (after := side ^ (1 << taxon)) in feasible
        ]
        for side in feasible
    }
    checked = local_maxima = 0
    for extra in range(extra_limit if unit_root else 0, extra_limit + 1):
        for mass in mass_vectors(size, extra):
            if unit_root and (mass[0] < max(mass) or (extra == 0 and shape[0])):
                continue
            scores = cut_scores(size, quartets, mass)
            if unit_root and not is_candidate(size, mass, scores):
                continue
            for side in bad:
                checked += 1
                if any(scores[after][0] > scores[side][0] for _, after in eligible[side]):
                    continue
                local_maxima += 1
                stalled = stalled_pass(side, scores, eligible)
                if stalled is not None:
                    return False, checked, local_maxima, (shape,mass,side,stalled,scores[side])
    return True, checked, local_maxima, None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("total", type=int)
    parser.add_argument("--start", default=4, type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--unit", action="store_true")
    mode.add_argument("--unit-root", action="store_true")
    args = parser.parse_args()
    for size in range(args.start, args.total + 1):
        check_count = local_maximum_count = 0
        for shape in rooted_shapes(size - 1):
            passed, checked, local_maxima, fail = okay(size, shape, 0 if args.unit else args.total - size,
                                                      args.unit_root)
            check_count += checked
            local_maximum_count += local_maxima
            if not passed:
                print(f"FAIL {size=} {shape=} {fail=}", flush=True)
                return 1
        print(f"{size=} {len(rooted_shapes(size - 1))=} {check_count=} {local_maximum_count=}", flush=True)
    return 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions to run the reference check.")
    raise SystemExit(main())
