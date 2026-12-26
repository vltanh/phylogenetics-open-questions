"""Exact arithmetic checks for the block construction and split certificates."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'code'))
from diagnostic import certifies, covers_split, evaluate, log_upper, pair_interval, project, sample_radius


def shape(n, right, lam):
    core = n - 1
    internal = list(range(-1, -(core - 2) - 1, -1))
    graph = defaultdict(dict)

    def join(x, y, corr):
        graph[x][y] = graph[y][x] = corr

    for a, b in zip(internal, internal[1:]):
        join(a, b, F(1, 2))
    attachments = ([internal[0]] * 3 if core == 3 else
                   [internal[0]] * 2 + internal[1:-1] + [internal[-1]] * 2)
    target = core - 1 if right else 0
    new = min(internal) - 1
    for i, node in enumerate(attachments):
        if i != target:
            join(node, i, F(1, 4) if i in (0, core-1) else F(1, 2))
        else:
            join(node, new, F(1, 2))
            join(new, i, F(1, 2))
            join(new, core, lam)
    return graph


def correlation(graph, a, b):
    todo = [(a, None, F(1))]
    while todo:
        u, parent, value = todo.pop()
        if u == b:
            return value
        todo.extend((v, u, value * t) for v, t in graph[u].items() if v != parent)
    raise AssertionError('disconnected')


def splits(graph, n):
    labels = set(range(n))
    result = set()
    for a, neighbors in graph.items():
        for b in neighbors:
            if a >= b:
                continue
            seen = {a}
            todo = [a]
            while todo:
                u = todo.pop()
                for v in graph[u]:
                    if v not in seen and {u, v} != {a, b}:
                        seen.add(v)
                        todo.append(v)
            side = seen & labels
            if min(len(side), n - len(side)) >= 2:
                result.add(frozenset(side if 0 in side else labels - side))
    return result


def g(q, x, y):
    return F(1) if x == y else -F(1, q - 1)


def block_change(q, bit):
    return g(q, 0, bit) - (g(q, 0, bit) + g(q, 1, bit))


def exact_allocations(n, q):
    lower = F(1, q) * F(1, 2*q)**(2*n-2)
    nu = lower**2/2
    mu = nu/2
    lam = nu/(4*q)
    source = shape(n, False, lam)
    target = shape(n, True, lam)
    assert not (splits(source, n) & splits(target, n))
    focal = n - 1
    assert all(correlation(source, i, j) == F(1, 2)**(2+j-i)
               for i, j in combinations(range(focal), 2))
    current = [correlation(source, i, focal) for i in range(focal)]
    for tree in (source, target):
        changed = [correlation(tree, i, focal) for i in range(focal)]
        wanted = [(1 - mu) * target_value - old for old, target_value in zip(current, changed)]
        plus = [(value / mu + 1) * F(q - 1, q) for value in wanted]
        assert all(0 <= prob <= 1 for prob in plus)
        mixed = [F(0)] * focal
        total = F(0)
        for bits in product((0, 1), repeat=focal):
            weight = F(1)
            for i, bit in enumerate(bits):
                weight *= plus[i] if bit == 0 else 1 - plus[i]
            total += weight
            for i, bit in enumerate(bits):
                mixed[i] += mu * weight * block_change(q, bit)
        assert total == 1 and mixed == wanted
        assert [(x + y) / (1 - mu) for x, y in zip(current, mixed)] == changed
        assert all(correlation(source, a, b) == correlation(tree, a, b)
                   for a, b in combinations(range(focal), 2))


def alignment_strings(rows, shifted):
    output = {taxon: '' for taxon in rows}
    for i in range(0, len(rows['z']), 2):
        for taxon, row in rows.items():
            a, b = row[i:i+2]
            if i // 2 not in shifted:
                output[taxon] += a + b
            elif taxon == 'z':
                output[taxon] += '-' + a + b
            else:
                output[taxon] += a + b + '-'
    return output


def counts(a, h):
    return {pair: (len(a[pair].keys() & h[pair].keys()),
                   len(a[pair].keys() - h[pair].keys()),
                   len(h[pair].keys() - a[pair].keys())) for pair in a}


def explicit_blocks():
    reference = {'a': 'AACCAACC', 'b': 'CCAACCAA', 'c': 'CCCCCCCC', 'z': 'ACACACAC'}
    first, second = [alignment_strings(reference, blocks) for blocks in ({0, 2}, {1, 3})]
    first_projection, second_projection, ref_projection = map(project, (first, second, reference))
    assert counts(first_projection, ref_projection) == counts(second_projection, ref_projection)
    assert counts(first_projection, ref_projection)['a', 'z'] == (4, 2, 4)
    for matrix in (first_projection, second_projection):
        for pair, h in ref_projection.items():
            a = matrix[pair]
            delta = abs(F(sum(a.values()), len(a)) - F(sum(h.values()), len(h)))
            assert delta <= 1 - F(len(a.keys() & h.keys()), max(len(a), len(h)))
    assert sum(first_projection['a', 'z'].values()) < sum(second_projection['a', 'z'].values())


def quartet_at_fixed_pendants():
    s = F(2, 3)
    for q in (2, 4, 20):
        mu = ((1-s)/q)**8 / 4
        assert 0 < mu < min(s*s / 2, (1-s*s)*(q-1)/q)
        u = 1 - mu / (4*s*s)
        a = s*s
        b = s*s*u
        good = ((a + mu/(q-1))*a, (b - mu)*b, (b-mu)*b)
        bad = ((a - mu)*a, (b + mu/(q-1))*b, (b-mu)*b)
        assert all(score > 0 for score in (*good, *bad))
        assert good[0] > max(good[1:]) and bad[1] > max(bad[0], bad[2])


def use_certificate():
    intervals = {('a', 'b'): (F(3,4), F(4,5)), ('c', 'd'): (F(3,4), F(4,5))}
    intervals.update({pair: (F(1,3), F(1,2)) for pair in
                      (('a','c'), ('b','d'), ('a','d'), ('b','c'))})
    assert certifies(('a','b','c','d'), intervals)
    assert not certifies(('a','c','b','d'), intervals)
    intervals['a','c'] = None
    assert certifies(('a','b','c','d'), intervals)
    intervals['a','d'] = None
    assert certifies(('a','b','c','d'), intervals)
    intervals['b','c'] = None
    intervals['b','d'] = None
    assert not certifies(('a','b','c','d'), intervals)
    rows = {'a': 'A'*4000, 'b': 'A'*4000, 'c': 'C'*2000 + 'A'*2000, 'd': 'C'*2000 + 'A'*2000}
    output = evaluate(rows, rows, [['a', 'b']], states=4, delta=0.05)
    assert output['certified_splits'] == [('a','b')]
    assert output['false_negative_upper_bound'] == 0
    assert output['false_negative_exact'] == '0'
    look = evaluate(rows, rows, [['a', 'b']], delta='1/20', look=4000)
    assert F(look['delta_exact']) == F(1, 20*4000*4001)
    assert look['false_negative_exact'] == '0'
    for mode in ('star', 'trees', 'cuts'):
        good = evaluate(rows, rows, [['c', 'd']], center='reference', cover=mode)
        assert good['certified_splits'] == [('a', 'b')]
        bad = evaluate(rows, rows, [['c', 'a']], center='reference', cover=mode)
        assert bad['false_negative_upper_bound'] == 1
    altered = {k: (v+'-'*4000 if k in 'ac' else '-'*4000+v) for k,v in rows.items()}
    assert not evaluate(altered, rows, [['a', 'b']])['certified_splits']
    direct = evaluate(altered, rows, [['a', 'b']], center='reference')
    assert direct['certified_splits'] == [('a', 'b')]


def exact_patterns():
    """Sum over all internal and leaf labels independently of the path-product formula."""
    for q in (2, 4):
        tree = shape(4, False, F(1, 8))
        law = defaultdict(F)
        nodes = sorted(tree)
        edges = [(i, j, t) for i in nodes for j, t in tree[i].items() if i < j]
        for values in product(range(q), repeat=len(nodes)):
            labels = dict(zip(nodes, values))
            mass = F(1, q)
            for i, j, t in edges:
                mass *= t*(labels[i] == labels[j]) + (1-t)/q
            law[tuple(labels[i] for i in range(4))] += mass
        assert sum(law.values()) == 1 and len(law) == q**4
        lower = F(1, q) * F(1, 2*q)**len(nodes)
        assert min(law.values()) >= lower
        for i, j in combinations(range(4), 2):
            expected = sum(m * g(q, x[i], x[j]) for x, m in law.items())
            assert expected == correlation(tree, i, j)


def exact_intervals():
    for n, length, delta in [(4, 1, F(1, 2)), (5, 117, F(1, 20)), (40, 877, F(1, 10**7)),
                             (7, 901, F(8, 9)), (13, 11, F(1, 3**150))]:
        count = n*(n-1)//2
        radius = sample_radius(count, length, delta)
        square = log_upper(2*count/delta) / (2*length)
        assert (radius-F(1, 2**64*length))**2 < square <= radius**2
        with localcontext() as ctx:
            ctx.prec = 90
            exact = ((Decimal(2*count*delta.denominator)/delta.numerator).ln()/(2*length)).sqrt()
            upper = Decimal(radius.numerator)/radius.denominator
            assert exact <= upper < exact + Decimal('1e-14')

    reference = {i: i % 7 == 0 for i in range(1000)}
    for keep in (0, 40, 900, 999, 1000):
        estimate = {i: mismatch for i, mismatch in reference.items() if i < keep}
        if keep:
            estimate[1000] = True
        box = pair_interval(estimate, reference, 4, 10, F(1, 20))
        direct = pair_interval(estimate, reference, 4, 10, F(1, 20), 'reference')
        assert direct is not None
        if keep:
            assert box[0] <= direct[0] <= direct[1] <= box[1]
        else:
            assert box is None


def crossing_tests():
    left, right = {'a', 'b', 'c'}, {'d', 'e', 'f'}
    intervals = {pair: (F(1, 2), F(1)) for side in (left, right)
                 for pair in combinations(sorted(side), 2)}
    for a, b in zip(sorted(left), sorted(right)):
        intervals[a, b] = (0, F(2, 5))
    assert covers_split(left, right, intervals, 'cuts')
    assert not covers_split(left, right, intervals, 'trees')
    assert not covers_split(left, right, intervals, 'star')
    intervals['a', 'd'] = None
    assert not covers_split(left, right, intervals, 'cuts')

    def cuts(side):
        ordered = sorted(side)
        for size in range(1, len(side)):
            for part in combinations(ordered, size):
                yield set(part)

    for n in range(4, 9):
        model = shape(n, False, F(1, 4))
        expected = splits(model, n)
        taxa = set(range(n))
        intervals = {(i, j): (t, t) for i, j in combinations(range(n), 2)
                     for t in [correlation(model, i, j)]}
        for side in cuts(taxa):
            if 0 not in side or min(len(side), n-len(side)) < 2:
                continue
            for cover in ('star', 'trees', 'cuts'):
                assert covers_split(side, taxa-side, intervals, cover) == (side in expected)

    # Enumerate missing cross distances and compare connectivity with the cut definition.
    left, right = {0, 1, 2}, {3, 4, 5}
    across = list(product(sorted(left), sorted(right)))
    intervals = {pair: (F(3, 5), F(1)) for side in (left, right)
                 for pair in combinations(sorted(side), 2)}
    for flags in product([False, True], repeat=len(across)):
        for pair, use in zip(across, flags):
            intervals[pair] = (F(0), F(1, 2)) if use else None
        exact = all(any(certifies(q, intervals)
                        for q in product(u, left-u, v, right-v))
                    for u in cuts(left) for v in cuts(right))
        assert exact == covers_split(left, right, intervals, 'cuts')
        for cover in ('star', 'trees'):
            assert exact or not covers_split(left, right, intervals, cover)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run this script with assertions enabled.')
    for n in range(4, 11):
        for q in (2, 4, 20):
            exact_allocations(n, q)
    explicit_blocks()
    quartet_at_fixed_pendants()
    use_certificate()
    exact_patterns()
    exact_intervals()
    crossing_tests()
    print('Verified the site law, block edits, disjoint tree limits, interval bounds and cut witnesses.')
