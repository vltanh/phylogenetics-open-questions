"""Exact small star grids and budgeted subtree selection. Run with Python 3.10+."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
from random import Random


def table(words, weights, cap, candidates=None):
    """Return exact clipped through values and work on the induced grid."""
    n = len(words)
    start, end = (0,) * n, tuple(map(len, words))
    if candidates is None:
        candidates = product(*(range(k+1) for k in end))
    cells = dict.fromkeys(candidates)
    assert list(cells) == sorted(cells)
    masks = tuple(product((0, 1), repeat=n))[1:]
    cost = sum(weights)
    edges = defaultdict(list)
    forward, backward = {start: 0}, {end: 0}
    for y in cells:
        for mask in masks:
            x = tuple(j-d for j, d in zip(y, mask))
            if x not in cells:
                continue
            group = defaultdict(int)
            for seq, i, d, w in zip(words, x, mask, weights):
                group[seq[i] if d else None] += w
            price = cost - max(group.values())
            edges[y].append((x, price))
            if x in forward:
                new = forward[x] + price
                forward[y] = min(new, forward.get(y, new))
    for y in reversed(cells):
        if y in backward:
            for x, price in edges[y]:
                new = backward[y] + price
                backward[x] = min(new, backward.get(x, new))
    result = {v: forward[v]+backward[v] for v in cells if v in forward and
              v in backward and forward[v]+backward[v] <= cap}
    return result, (len(cells), len(masks)*len(cells), sum(map(len, edges.values())))


def parts(words, weights, indices, cap):
    return table([words[i] for i in indices], [weights[i] for i in indices], cap)


def feasible(sets, capacity, fees, budget):
    load = defaultdict(int)
    def visit(i, z, money):
        if i == len(sets):
            yield z
            return
        for t in range(capacity-max(load[e] for e in sets[i])+1):
            pay = fees[i] if t else 0
            if money < pay:
                continue
            for e in sets[i]:
                load[e] += t
            yield from visit(i+1, z+(t,), money-pay)
            for e in sets[i]:
                load[e] -= t
    yield from visit(0, (), budget)


@lru_cache(None)
def pair_masks(n):
    pairs = tuple(combinations(range(n), 2))
    # Positive prices suffice to restrict the test to maximal load patterns.
    return tuple(tuple(i for i, t in enumerate(z) for _ in range(t))
                 for z in feasible(pairs, 2, [0]*len(pairs), 0)
                 if sum(sum(t for t, s in zip(z, pairs) if e in s) < 2
                        for e in range(n)) <= 1)


def passes(v, pairs, cap):
    scores = []
    for i, j in combinations(range(len(v)), 2):
        price = pairs[i, j].get((v[i], v[j]))
        if price is None:
            return False
        scores.append(price)
    return all(sum(scores[j] for j in z) <= 2*cap for z in pair_masks(len(v)))


def experiment(words, weights, cap, dense=True):
    n = len(words)
    pairs, index = {}, {}
    common = []
    for i, j in combinations(range(n), 2):
        pairs[i, j], work = parts(words, weights, (i, j), cap)
        common.append(work)
        if i == 0:
            index[j] = defaultdict(list)
            for a, b in pairs[i, j]:
                index[j][a].append(b)

    def run(chain):
        steps = []
        old = pairs[0, 1]
        for k in (range(3, n+1) if chain else [n]):
            if chain:
                joined = [v+(b,) for v in old for b in index[k-1][v[0]]]
            else:
                joined = [(a,)+v for a in range(len(words[0])+1)
                          for v in product(*(index[j][a] for j in range(1, k)))]
            allowed = [v for v in joined if passes(v, pairs, cap)]
            old, work = table(words[:k], weights[:k], cap, allowed)
            steps.append([len(joined), *work, len(old)])
            if dense:
                assert old == table(words[:k], weights[:k], cap)[0]
        return old, steps
    direct, flat = run(False)
    final, chain = run(True)
    assert final == direct
    return dict(n=n, m=len(words[0]), pairs=list(map(sum, zip(*common))),
                direct=flat, chain=chain), final


def optimizer(parent, sets, prices, fees, capacity, budget):
    """Edge i joins i to parent[i]. Root is zero. Positive edge indices only."""
    children = [[] for _ in parent]
    for e in range(1, len(parent)):
        assert 0 <= parent[e] < e
        children[parent[e]].append(e)
    pick = [min(s) for s in sets]
    for s in sets:
        reached = {min(s)}
        for e in sorted(s)[1:]:
            assert parent[e] in reached or any(parent[f] == parent[e] for f in reached)
            reached.add(e)
    messages = {}
    trials = 0
    for v in reversed(range(len(parent))):
        here = [i for i, s in enumerate(sets) if v in s]
        records = [{}] if v == 0 else [
            {i: z.count(i) for i in here}
            for z in combinations_with_replacement(here + [None], capacity)]
        entries = []
        for record in records:
            best = {}
            for choice in product(*(messages[e] for e in children[v])):
                trials += 1
                merged = record.copy()
                legal = True
                for codes, _, _, _ in choice:
                    for i, count in codes.items():
                        if merged.setdefault(i, count) != count:
                            legal = False
                            break
                    if not legal:
                        break
                if not legal:
                    continue
                own = {i: t for i, t in record.items() if t and pick[i] == v}
                cost = sum(fees[i] for i in own) + sum(c[1] for c in choice)
                if cost > budget:
                    continue
                value = sum(prices[i]*t for i, t in own.items()) + sum(c[2] for c in choice)
                if cost not in best or best[cost][0] < value:
                    for _, _, _, w in choice:
                        assert own.keys().isdisjoint(w)
                        own.update(w)
                    best[cost] = (value, own)
            entries.extend((record, b, value, wit) for b, (value, wit) in best.items())
        messages[v] = entries
    _, cost, value, witness = max(messages[0], key=lambda c: c[2])
    z = tuple(witness.get(i, 0) for i in range(len(sets)))
    assert sum(c for t, c in zip(z, fees) if t) == cost <= budget
    assert sum(t*p for t, p in zip(z, prices)) == value
    assert all(sum(t for t, s in zip(z, sets) if e in s) <= capacity
               for e in range(1, len(parent)))
    return value, z, trials


def upper(words, weights):
    ans = 0
    for a in range(max(map(len, words))):
        group = defaultdict(int)
        for s, w in zip(words, weights):
            group[s[a] if a < len(s) else None] += w
        ans += sum(weights) - max(group.values())
    return ans


def lazy(words, weights):
    n = len(words)
    parent = [0]*(n+1)
    sets = [s for k in (2, 3) for s in combinations(range(1, n+1), k)]
    inputs = [([words[i-1] for i in s], [weights[i-1] for i in s]) for s in sets]
    fees = [len(s)-2 for s in sets]
    price = [upper(*x) for x in inputs]
    known = set()
    def solve(i):
        result, work = table(*inputs[i], price[i])
        known.add(i)
        price[i] = result[(0,)*len(sets[i])]
        return work
    for i, fee in enumerate(fees):
        if fee == 0:
            solve(i)
    log = []
    while True:
        value, z, trials = optimizer(parent, sets, price, fees, 2, 1)
        todo = [i for i, t in enumerate(z) if t and i not in known]
        log.append(dict(score=value, trials=trials, queries=[list(sets[i]) for i in todo],
                        work=[list(solve(i)) for i in todo]))
        if not todo:
            break
    witness = [[list(s), t] for s, t in zip(sets, z) if t]
    for i in range(len(sets)):
        if i not in known:
            solve(i)
    assert value == max(sum(t*p for t, p in zip(x, price))
                        for x in feasible(sets, 2, fees, 1))
    return dict(words=words, weights=weights, steps=log, witness=witness)


def checks():
    rng = Random(92197)
    for _ in range(80):
        words = [''.join(rng.choices('ABC', k=rng.randrange(4))) for _ in range(4)]
        w = [rng.randint(1, 5) for _ in words]
        experiment(words, w, rng.randint(0, upper(words, w)+3))
    parent = [0, 0, 0, 1, 1, 2, 2]
    sets = [(3, 4), (5, 6), (1, 2, 3, 5), (1, 2, 4, 6), (1, 2, 3, 4, 5),
            (1, 2, 4, 5, 6), (1, 2, 3, 5, 6)]
    for _ in range(40):
        cap, budget = rng.randint(1, 3), rng.randint(0, 7)
        fees = [rng.randrange(4) for _ in sets]
        prices = [rng.randrange(16) for _ in sets]
        value, _, _ = optimizer(parent, sets, prices, fees, cap, budget)
        assert value == max(sum(t*p for t, p in zip(z, prices))
                            for z in feasible(sets, cap, fees, budget))
    for words, expected in [(['AA0','BB0','CC0'], 4), (['100','010','001'], 3)]:
        assert all(table(x, [1, 1], 6)[0][0, 0] == 2 for x in combinations(words, 2))
        assert table(words, [1]*3, 6)[0][0, 0, 0] == expected
    runs = []
    for n, m in [(4, 4), (4, 8), (4, 12), (5, 5)]:
        big = 4*(n-3)
        weights = [big]*3+[1]*(n-3)
        for name, symbols, cap in [('split', 'ABC'+'A'*(n-3), 2*big*m), ('equal', 'A'*n, 0)]:
            words = [s*m for s in symbols]
            stats, values = experiment(words, weights, cap)
            assert values == {(j,)*n: cap for j in range(m+1)}
            runs.append(dict(case=name, **stats))
    examples = [lazy(['AAAA','BBBB','CCCC','AAAA'], [4, 4, 4, 1]),
                lazy(['BAAA','CAAB','CBCA','ACCB'], [1]*4),
                lazy(['ABAB','CACC','BABC','AABC'], [4, 4, 4, 1])]
    return dict(runs=runs, selection=examples)


if __name__ == '__main__':
    data = checks()
    assert data == json.loads(Path(__file__).with_name('results.json').read_text())
    print('Exact clipped tables, selection certificates and work records agree.')
