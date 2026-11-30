"""Independent exact checks for the low-penalty rank construction and quartet transfer."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, comb
from random import Random


def pairs(n):
    return combinations(range(n), 2)


def weak_ranks(n):
    for levels in range(1, n + 1):
        for ranks in product(range(levels), repeat=n):
            if len(set(ranks)) == levels:
                yield ranks


def profile_cost(orders, ranks, p):
    return sum(p if ranks[x] == ranks[y] else int((ranks[x] < ranks[y]) != (order.index(x) < order.index(y)))
               for order in orders for x, y in pairs(len(ranks)))


def construction(votes, p):
    n, m = len(votes[0]), len(votes)
    s = n * n
    correction = {}
    for x in range(n):
        for y in range(x + 1, n):
            correction[s + x, s + y] = sum(1 if v.index(x) < v.index(y) else -1 for v in votes)
        d = 0
        for j in range(s):
            # The type order puts slot j before candidate x, opposite to d's convention.
            correction[j, s + x] = -d
            d = int((j + 1) % n != x) - int(j % n != x) - d
    T = sum(map(abs, correction.values()))
    B = max(1, m, ceil((T + 1) / (2 * p)), ceil((s + 1) / (1 - 2 * p)))
    F = B + T
    M = 2 * F * (n * s + comb(n, 2)) + 1
    size = n + s
    profile = Counter()
    profile[tuple(range(size))] += B
    profile[tuple(reversed(range(s, size))) + tuple(range(s))] += B
    for (a, b), delta in correction.items():
        if delta:
            u, v = (a, b) if delta > 0 else (b, a)
            tail = tuple(k for k in range(size) if k not in (u, v))
            profile[(u, v) + tail] += abs(delta)
            profile[tail[::-1] + (u, v)] += abs(delta)
    assert sum(profile.values()) == 2 * F
    margins = {}
    for a, b in pairs(size):
        actual = sum(count * (1 if order.index(a) < order.index(b) else -1)
                     for order, count in profile.items())
        wanted = B * int(b < s) + correction.get((a, b), 0)
        assert actual == 2 * wanted
        margins[a, b] = wanted
    return n, s, F, M, margins, profile


def reduced_cost(n, s, F, M, margins, p, ranks):
    ans = s * comb(M, 2) * 2 * F * p
    for (x, y), d in margins.items():
        price = 2 * F * p if ranks[x] == ranks[y] else F - d if ranks[x] < ranks[y] else F + d
        ans += price * (M if x < s else 1) * (M if y < s else 1)
    return ans


def check_ranks():
    rng = Random(212)
    total = 0
    for n in (2, 3, 4):
        for p in map(Fraction, ('1/100', '1/4', '1/3', '49/100')):
            votes = [tuple(rng.sample(range(n), n)) for _ in range(4)]
            _, s, F, M, margins, profile = construction(votes, p)
            valid = []
            for perm in permutations(range(n)):
                v = [perm.index(x) for x in range(n)]
                r = list(range(s)) + [v[x] * n + x for x in range(n)]
                valid.append((reduced_cost(n, s, F, M, margins, p, r), profile_cost(votes, v, p)))
            assert len({val - 2 * k for val, k in valid}) == 1
            optimum = min(val for val, _ in valid)
            # All weak placements, including backward and coincident slots, for n=2.
            if n == 2:
                for r in weak_ranks(n + s):
                    assert reduced_cost(n, s, F, M, margins, p, r) >= optimum
                    total += 1
            for x in range(n):
                # All occupied slots and all gaps between, before and after slots.
                prices = []
                for pos in range(-1, 2 * s):
                    price = 0
                    for j in range(s):
                        d = margins[j, s + x]
                        price += 2 * F * p if pos == 2 * j else F - d if 2 * j < pos else F + d
                    prices.append((price, pos))
                best = min(a for a, _ in prices)
                assert {pos for val, pos in prices if val == best} == {2 * j for j in range(x, s, n)}
            # Materialize two clones per slot using the actual strict rankings.
            labels = [(k, i) for k in range(n + s) for i in range(2 if k < s else 1)]
            if n == 2:
                doubled = [(tuple((k, i) for k in order for i in (
                    tuple(reversed(range(2))) if k < s and rev else range(2 if k < s else 1))), count)
                    for order, count in profile.items() for rev in (False, True)]
                rank = {q: rng.randrange(4) for q in labels}
                def clone_score(r):
                    return sum(count * sum(p if r[a] == r[b] else int((r[a] < r[b]) != (o.index(a) < o.index(b)))
                                           for a, b in combinations(labels, 2)) for o, count in doubled)
                old = clone_score(rank)
                values = []
                for reps in product(range(2), repeat=s):
                    r = {q: rank[(q[0], reps[q[0]])] if q[0] < s else rank[q] for q in labels}
                    typ = [r[(i, 0)] for i in range(s + n)]
                    score = clone_score(r)
                    assert score == 2 * reduced_cost(n, s, F, 2, margins, p, typ)
                    values.append(score)
                assert sum(values) <= len(values) * old
    return total


@lru_cache(None)
def trees(n):
    # Deletion of the highest label is the inverse of exactly one extension.
    if n == 3:
        return (((-1, 0), (-1, 1), (-1, 2)),)
    result = []
    for old in trees(n - 1):
        internals = {a for edge in old for a in edge if a < 0}
        new = min(internals) - 1
        for vertex in internals:
            result.append(old + ((vertex, n - 1),))
        for i, (x, y) in enumerate(old):
            result.append(old[:i] + old[i+1:] + ((x, new), (y, new), (new, n-1)))
    return tuple(result)


def splits(links):
    neighbors = {}
    for x, y in links:
        neighbors.setdefault(x, []).append(y)
        neighbors.setdefault(y, []).append(x)
    def below(x, parent):
        mask = (1 << x) if x >= 0 else 0
        for y in neighbors[x]:
            if y != parent:
                mask |= below(y, x)
        return mask
    return tuple(below(x, y) for x, y in links if x < 0 and y < 0)


def resolution(sides, q):
    bits = [1 << i for i in q]
    mask = sum(bits)
    for side in sides:
        intersect = mask & side
        if intersect.bit_count() == 2:
            same = intersect if intersect & bits[0] else mask ^ intersect
            return next(i for i in range(1, 4) if same & bits[i])
    return 0


def caterpillar(n, H, ranks):
    # Ordinary leaves 0..n-1; two fixed resolved end subtrees, joined to the ranked spine.
    left = tuple(range(n, n + H))
    right = tuple(range(n + H, n + 2 * H))
    def mask(group):
        return sum(1 << i for i in group)
    fixed = [mask(group[:j]) for group in (left, right) for j in range(2, H + 1)]
    return tuple(fixed + [mask(right) | mask(i for i in range(n) if ranks[i] >= v)
                          for v in set(ranks)])


def check_trees():
    total = 0
    for n, H in ((3, 1), (3, 2), (4, 1)):
        votes = [tuple(range(n)), tuple(reversed(range(n))), tuple(range(1, n)) + (0,)]
        ranks = [[v.index(x) for x in range(n)] for v in votes]
        gene_splits = [caterpillar(n, H, rank) for rank in ranks]
        labels = n + 2 * H
        qs = list(combinations(range(labels), 4))
        observed = [[resolution(sp, q) for sp in gene_splits] for q in qs]
        assert all(all(o) for o in observed)
        hist = [{i: o.count(i) for i in (1, 2, 3)} for o in observed]
        ps = list(map(Fraction, ('0','1/5','1/2','3/5','2/3','1','3/2')))
        best_tree = {p: None for p in ps}
        def counts(out):
            return (sum(len(votes) - row[r] for row, r in zip(hist, out) if r),
                    out.count(0) * len(votes))
        for t in trees(labels):
            sp = splits(t)
            out = [resolution(sp, q) for q in qs]
            wrong, unresolved = counts(out)
            for p in ps:
                cost = wrong + unresolved * p
                if best_tree[p] is None or cost < best_tree[p]:
                    best_tree[p] = cost
            for w in range(n, n+H):
                for z in range(n+H, labels):
                    # Tree distance counts separating internal edges; pendant edges
                    # cancel in comparisons between distinct ordinary labels.
                    distance = lambda i, j: sum(((s >> i) ^ (s >> j)) & 1 for s in sp)
                    level = [distance(w,z)+distance(w,x)-distance(z,x) for x in range(n)]
                    for x, y in pairs(n):
                        o = resolution(sp, (w,x,y,z))
                        assert o == 1 if level[x] < level[y] else o == 2 if level[y] < level[x] else o in (0,3)
            total += 1
        for p in ps:
            ranks = list(weak_ranks(n)) if p < Fraction(1, 2) else list(permutations(range(n)))
            least = min(profile_cost(votes,r,p) for r in ranks)
            witness = next(r for r in ranks if profile_cost(votes,r,p)==least)
            guess = [resolution(caterpillar(n,H,witness),q) for q in qs]
            wrong, ties = counts(guess)
            R = len(votes)*max(1,p)*(2*H*comb(n,3)+comb(n,4))
            assert H*H*least <= best_tree[p] <= wrong+ties*p <= H*H*least+R
            if not p:
                assert best_tree[p]==0
    return total


if __name__ == '__main__':
    print(f'{check_ranks():,} arbitrary weak slot placements checked')
    print(f'{check_trees():,} unrooted labelled output trees checked')
