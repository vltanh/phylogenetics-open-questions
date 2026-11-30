#!/usr/bin/env python3
"""Exact DCT distances for all labelled caterpillars.

Raw input: leaf labels 0,...,n-1; an internal node is (time,left,right).
Times are arbitrary positive integers and must strictly increase along the
caterpillar spine.  The implementation is iterative, including input parsing.

The default inversion backend is a Fenwick tree, giving O(n log n) arithmetic
operations and O(n) space.  The reduction needs one ordinary permutation
inversion count plus O(n) work; the Chan--Patrascu word-RAM backend establishes
the theoretical O(n sqrt(log n)) bound, but is not implemented here.
"""
from dataclasses import dataclass
from typing import Callable, Sequence
import argparse
import json


@dataclass(frozen=True)
class Caterpillar:
    order: tuple[int, ...]
    times: tuple[int, ...]

    @property
    def n(self):
        return len(self.order)


@dataclass(frozen=True)
class Certificate:
    distance: int
    ranked_distance: int
    height_distance: int
    inversion_count: int
    record_correction: int
    leaf_l1: int
    bottleneck: int
    source_minimum: int
    target_minimum: int


def parse(tree, *, maximum_time=None) -> Caterpillar:
    """Validate and read a raw caterpillar in O(n) operations, without recursion."""
    outside, descending, node = [], [], tree
    while not isinstance(node, int) or isinstance(node, bool):
        if not isinstance(node, (tuple, list)) or len(node) != 3:
            raise ValueError('an internal node must be (time,left,right)')
        time, left, right = node
        if isinstance(time, bool) or not isinstance(time, int) or time <= 0:
            raise ValueError('internal times must be positive integers')
        descending.append(time)
        left_leaf = isinstance(left, int) and not isinstance(left, bool)
        right_leaf = isinstance(right, int) and not isinstance(right, bool)
        if left_leaf and right_leaf:
            bottom = (left, right)
            break
        if left_leaf == right_leaf:
            raise ValueError('a caterpillar has a leaf child at every internal node')
        outside.append(left if left_leaf else right)
        node = right if left_leaf else left
    else:
        raise ValueError('a caterpillar needs at least two leaves')
    order = bottom + tuple(reversed(outside))
    times = tuple(reversed(descending))
    n = len(order)
    present = bytearray(n)
    for a in order:
        if a < 0 or a >= n or present[a]:
            raise ValueError('leaf labels must be exactly 0,...,n-1 without repetitions')
        present[a] = 1
    if any(a >= b for a, b in zip(times, times[1:])):
        raise ValueError('internal times must strictly increase along the spine')
    if maximum_time is not None and times[-1] > maximum_time:
        raise ValueError('root exceeds the supplied maximum time')
    return Caterpillar(order, times)


def make_tree(order: Sequence[int], times: Sequence[int]):
    """Construct raw input without recursion. Validation is performed by parse."""
    if len(order) < 2 or len(times) != len(order)-1:
        raise ValueError('expected n leaves and n-1 times')
    tree = (times[0], order[0], order[1])
    for j in range(2, len(order)):
        tree = (times[j-1], tree, order[j])
    return tree


def fenwick_inversions(permutation: Sequence[int]) -> int:
    """Count strict inversions of a permutation of 0,...,n-1."""
    n = len(permutation)
    bit = [0]*(n+1)
    answer = 0
    for seen, a in enumerate(permutation):
        k, below = a+1, 0
        while k:
            below += bit[k]
            k -= k & -k
        answer += seen-below
        k = a+1
        while k <= n:
            bit[k] += 1
            k += k & -k
    return answer


def ranked_reduction(source: Caterpillar, target: Caterpillar):
    """Return one permutation and the published strict-record correction.

    Orient the source cherry increasingly by target rank, and stably distinguish
    the two target-cherry entries.  These two choices remove exactly the pairs
    ignored by the published strict parent-rank inversion definition.
    """
    n = source.n
    rank = [0]*n
    for k, a in enumerate(target.order):
        rank[a] = max(0, k-1)
    order = list(source.order)
    if rank[order[0]] > rank[order[1]]:
        order[0], order[1] = order[1], order[0]
    permutation, zeros, correction, least = [], 0, 0, n
    before_zero = True
    for a in order:
        r = rank[a]
        if r == 0:
            permutation.append(zeros)
            zeros += 1
            before_zero = False
        else:
            permutation.append(r+1)
            if before_zero and r < least:
                correction += 1
                least = r
    return permutation, correction


def attachments(tree: Caterpillar) -> list[int]:
    """Leaf-parent heights after subtracting zero-based occupied rank."""
    h = [0]*tree.n
    h[tree.order[0]] = h[tree.order[1]] = tree.times[0]
    for k in range(2, tree.n):
        h[tree.order[k]] = tree.times[k-1]-(k-1)
    return h


def profile_formula(h: Sequence, g: Sequence):
    """Intrinsic caterpillar L1 formula; works with exact rational profiles too.

    Each valid physical profile has its minimum attained at least twice.
    Raw discrete caterpillars satisfy this after occupied-rank subtraction.
    """
    if len(h) != len(g) or len(h) < 2:
        raise ValueError('profiles must have the same length, at least two')
    alpha, beta = min(h), min(g)
    bottleneck = min(max(a,b) for a,b in zip(h,g))
    leaf_l1 = sum(abs(a-b) for a,b in zip(h,g))
    return leaf_l1-2*bottleneck+alpha+beta


def distance(source, target, *, maximum_time=None,
             inversion_counter: Callable[[Sequence[int]], int] = fenwick_inversions,
             certificate=False):
    """Compute the complete DCT_m distance, not only its height contribution."""
    t, r = parse(source, maximum_time=maximum_time), parse(target, maximum_time=maximum_time)
    if t.n != r.n:
        raise ValueError('both trees must use the same leaf set')
    permutation, correction = ranked_reduction(t, r)
    inversions = inversion_counter(permutation)
    ranked = inversions-correction
    h, g = attachments(t), attachments(r)
    alpha, beta = min(h), min(g)
    bottleneck = min(max(a,b) for a,b in zip(h,g))
    leaf_l1 = sum(abs(a-b) for a,b in zip(h,g))
    height = leaf_l1-2*bottleneck+alpha+beta
    result = Certificate(ranked+height, ranked, height, inversions, correction,
                         leaf_l1, bottleneck, alpha, beta)
    return result if certificate else result.distance


def four_piece_profiles(h: Sequence, g: Sequence):
    """Explicit optimal coarse-cherry-chart route for the continuous formula."""
    m = min(max(a,b) for a,b in zip(h,g))
    raised_h = tuple(max(a,m) for a in h)
    middle = tuple(max(min(a,b),m) for a,b in zip(h,g))
    raised_g = tuple(max(b,m) for b in g)
    return tuple(h), raised_h, middle, raised_g, tuple(g)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON file containing {"source": tree, "target": tree}')
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    result = distance(data['source'], data['target'], maximum_time=data.get('m'), certificate=True)
    print(json.dumps(result.__dict__, indent=2))
