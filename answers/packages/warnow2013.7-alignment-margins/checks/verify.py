"""Exact arithmetic checks for the block construction and split certificates."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'code'))
from diagnostic import certifies, evaluate, project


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
            join(node, i, F(4, 9))
        else:
            join(node, new, F(2, 3))
            join(new, i, F(2, 3))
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
    mu = F(1, 2 * (6 * q)**(4 * n))
    lam = mu / (4 * q)
    source = shape(n, False, lam)
    target = shape(n, True, lam)
    assert not (splits(source, n) & splits(target, n))
    focal = n - 1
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
    mu = F(1, 10000)
    u = 1 - mu / 10
    for q in (2, 4, 20):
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
    assert not certifies(('a','b','c','d'), intervals)
    rows = {'a': 'A'*4000, 'b': 'A'*4000, 'c': 'C'*2000 + 'A'*2000, 'd': 'C'*2000 + 'A'*2000}
    output = evaluate(rows, rows, [['a', 'b']], states=4, delta=0.05)
    assert output['certified_splits'] == [('a','b')]
    assert output['false_negative_upper_bound'] == 0


if __name__ == '__main__':
    for n in range(4, 11):
        for q in (2, 4, 20):
            exact_allocations(n, q)
    explicit_blocks()
    quartet_at_fixed_pendants()
    use_certificate()
    print('Passed 21 rational model/size cases, valid gapped block checks and split certificates.')
