"""Decision and exact tree reconstruction for a complete quartet profile.

JSON input uses integer labels 0,...,n-1 and rows [a,b,c,d] voting for ab|cd.
The large-order decision certificate can be checked from n and k alone, once
completeness is established. The subset solver returns an optimal tree.
"""

import json
import sys
from random import SystemRandom
from fractions import Fraction
from functools import lru_cache
from math import comb


def lower_bound(n):
    """Four-cohort excess bound, returned exactly."""
    h = n // 4
    if h == 0:
        return Fraction(0)
    rate = Fraction(comb(h - 1, (h - 1) // 2), 2 ** (h - 1))
    return (h * rate) ** 4 / 24


def normalize(n, rows):
    if type(n) is not int or n < 4:
        raise ValueError("n must be an integer of at least four")
    pairs = {}
    for row in rows:
        if len(row) != 4 or any(type(x) is not int or not 0 <= x < n for x in row):
            raise ValueError("each row must contain four valid taxon labels")
        a, b, c, d = (1 << x for x in row)
        support = a | b | c | d
        if support.bit_count() != 4 or support in pairs:
            raise ValueError("each four-set must occur exactly once")
        pairs[support] = (a, b, c | d)
    if len(pairs) != comb(n, 4):
        raise ValueError("profile is incomplete")
    return tuple(pairs.values())


def exact(n, rows):
    """A vote is charged once, at the branching vertex of its first pair."""
    full = (1 << n) - 1

    def charge(left, right, outside):
        total = 0
        sectors = (left, right, outside)
        for a, b, cd in rows:
            for i, sector in enumerate(sectors):
                if cd & sector == cd:
                    u, v = sectors[(i + 1) % 3], sectors[(i + 2) % 3]
                    if (a & u and b & v) or (a & v and b & u):
                        total += 1
                    break
        return total

    @lru_cache(None)
    def best(s):
        if s.bit_count() == 1:
            return 0, s.bit_length() - 1
        high, tree = -1, None
        left = (s - 1) & s
        while left:
            right = s ^ left
            if left < right:
                v, l = best(left)
                w, r = best(right)
                count = v + w + charge(left, right, full ^ s)
                if count > high:
                    high, tree = count, (l, r)
            left = (left - 1) & s
        return high, tree

    return best(full)


def sampled_scaffolds(n, rng):
    h = n // 4
    order = list(range(n))
    rng.shuffle(order)
    bins = [[], [], [], []]
    for pos, taxon in enumerate(order):
        cohort = pos // h
        bit = rng.getrandbits(1) if pos < 4*h else 0
        color = bit if cohort == 0 else 2 + bit if cohort == 1 else 2*bit
        bins[color].append(taxon)

    def join(left, right):
        return right if left is None else left if right is None else (left, right)

    subtrees = []
    for taxa in bins:
        tree = None
        for taxon in reversed(taxa):
            tree = join(taxon, tree)
        subtrees.append(tree)
    p, q, r, s = subtrees
    return join(join(p, r), join(q, s)), join(join(p, s), join(q, r))


def display_score(tree, normalized):
    stack, partial, clades = [(tree, False)], [], []
    while stack:
        node, closing = stack.pop()
        if isinstance(node, int):
            partial.append(1 << node)
        elif closing:
            leaves = partial.pop() | partial.pop()
            clades.append(leaves)
            partial.append(leaves)
        else:
            stack.extend(((node, True), (node[1], False), (node[0], False)))
    return sum(any((clade & (a | b | cd)) in (a | b, cd) for clade in clades)
               for a, b, cd in normalized)


def sample_witness(n, normalized, threshold, rng):
    attempts = 0
    while True:
        attempts += 1
        for tree in sampled_scaffolds(n, rng):
            score = display_score(tree, normalized)
            if score >= threshold:
                return {"yes": True, "method": "sampled scaffold", "score": score,
                        "tree": tree, "draws": attempts}


def decide(n, rows, k, witness=False, rng=None):
    if type(k) is not int or k < 0:
        raise ValueError("k must be a nonnegative integer")
    if type(witness) is not bool:
        raise ValueError("witness must be a Boolean")
    normalized = normalize(n, rows)
    m = len(normalized)
    bound = lower_bound(n)
    threshold = (m + 3 * k + 2) // 3
    lower = Fraction(m, 3) + bound
    guaranteed = -(-lower.numerator // lower.denominator)
    if witness and k <= bound:
        return sample_witness(n, normalized, threshold, rng if rng is not None else SystemRandom())
    if not witness and guaranteed >= threshold:
        return {"yes": True, "method": "four-cohort bound", "minimum_score": guaranteed}
    if threshold > m:
        return {"yes": False, "method": "total vote count"}
    count, tree = exact(n, normalized)
    return {"yes": count >= threshold, "method": "subset recurrence", "optimum": count, "tree": tree}


if __name__ == "__main__":
    try:
        instance = json.load(sys.stdin)
        print(json.dumps(decide(instance["n"], instance["rows"], instance["k"], instance.get("witness", False))))
    except (TypeError, KeyError, ValueError) as error:
        sys.exit(str(error))
