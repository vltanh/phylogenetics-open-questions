"""Reconstruct small profiles by Prüfer words, graph switchings and exhaustive repairs."""
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from estimate import Network, estimate, fit, networks


def trees(n, g):
    for k in range(1, n-1):
        internal = range(n, n+k)
        for word in product(internal, repeat=n+k-2):
            if any(word.count(v) != 2 and word.count(v) < g-1 for v in internal):
                continue
            if sorted(internal, key=word.index) != list(internal):
                continue
            left = set(range(n+k))
            adj = {v: set() for v in left}
            for j, v in enumerate(word):
                w = min(left.difference(word[j:]))
                adj[v].add(w)
                adj[w].add(v)
                left.remove(w)
            u, v = left
            adj[u].add(v)
            adj[v].add(u)
            yield adj, internal


def cycles(neighbors, g):
    if len(neighbors) == 3:
        yield ()
    if len(neighbors) >= g:
        v = min(neighbors)
        for p in permutations(neighbors - {v}):
            if p[0] > p[-1]:
                continue
            order = (v,) + p
            for i in range(len(order)):
                yield order[i:] + order[:i]


def component(start, links):
    found = {start}
    while True:
        more = {v for e in links if not e.isdisjoint(found) for v in e}
        if more <= found:
            return found
        found |= more


def switched(adj, internal, rings, n):
    full = (1 << n)-1

    def normalize(side):
        bits = sum(1 << i for i in range(n) if i in side)
        return min((bits, bits ^ full), key=lambda t: (t.bit_count(), t))

    def port(u, v):
        return (u, v) if rings.get(u) else u

    links = {frozenset((port(u, v), port(v, u))) for u in adj for v in adj[u]}
    bridges = links.copy()
    incoming = {}
    orderings = []
    for u in internal:
        if not rings[u]:
            continue
        walk = [(u, v) for v in rings[u]]
        edges = [frozenset((walk[i-1], x)) for i, x in enumerate(walk)]
        incoming[walk[0]] = edges[:2]
        links.update(edges)
        orderings.append((walk, set(edges)))

    # In the forest of ordinary edges each hybrid is a source.
    forest = links.difference(*incoming.values())
    for h in incoming:
        if component(h, forest).intersection(incoming) != {h}:
            return None

    def cuts(edges, graph):
        return {normalize(component(next(iter(e)), graph - {e})) for e in edges}

    shown = set()
    for deleted in product(*incoming.values()):
        tree = links.difference(deleted)
        assert len(component(0, tree)) == len(tree)+1
        shown.update(cuts(tree, tree))
    marks = []
    for walk, edges in orderings:
        order = tuple(sum(1 << i for i in range(n) if i in part)
                      for x in walk for part in [component(x, links - edges)])
        marks.append(min(order, order[:1] + order[:0:-1]))
    return Network(n, tuple(sorted(cuts(bridges, links))), tuple(sorted(marks)), tuple(sorted(shown)))


def compare(n, g):
    reference = set()
    for adj, internal in trees(n, g):
        for choice in product(*(cycles(adj[v], g) for v in internal)):
            net = switched(adj, internal, dict(zip(internal, choice)), n)
            if net is not None:
                assert net not in reference
                reference.add(net)
    for net in networks(n, g):
        reference.remove(net)
    assert not reference


def repairs():
    n = 4
    labels = [[5, 4, 4, 8], [8, 4, 5, 9], [5, 6, 4, 5]]
    for net in networks(n, 4):
        choices = [''.join(str((bits >> i) & 1) for i in range(n))
                   for a in net.splits for bits in (a, a ^ 15)]
        for calls in [['00?0', '?101', '110?'], ['0000', '1111', '0???'], ['????']*3]:
            for mode, groups in [(labels, labels), ('columns', [[j]*n for j in range(3)]),
                                 ('cells', [list(range(j*n, j*n+n)) for j in range(3)])]:
                def charge(panel):
                    return {groups[j][i] for j, col in enumerate(calls) for i, val in enumerate(col)
                            if val != '?' and val != panel[j][i]}
                got = fit(net, calls, mode)
                assert all(col in choices for col in got['completion'])
                assert sorted(charge(got['completion'])) == got['charged']
                assert got['cost'] == len(got['charged']) == min(
                    len(charge(y)) for y in product(choices, repeat=len(calls)))


def robustness():
    cases = ['110000', '011000', '100001', '000011']
    expected = [[[0], [1], [2], [3], [4], [5]]]
    exact = estimate(6, cases, budget=0)
    assert exact['forced_cycles'] == expected and exact['feasible'] == 1
    assert [1, 2, 3] in exact['forced_splits'] or [0, 4, 5] in exact['forced_splits']
    for j in range(len(cases)):
        assert estimate(6, cases[:j]+cases[j+1:])['feasible'] > 1
    noisy = cases * 3
    noisy[0] = '101000'
    recovered = estimate(6, noisy, budget=1)
    assert recovered['forced_cycles'] == expected and recovered['minimum_errors'] == 1
    assert estimate(6, cases * 2 + ['101000'], budget=1)['feasible'] == 1
    assert estimate(6, ['101000'] + (cases * 2)[1:], budget=1)['feasible'] > 1
    assert not estimate(4, ['1100', '1010'], budget=0)['feasible']
    assert estimate(4, ['1100', '1010'])['minimum_errors'] == 1
    assert estimate(2, [])['feasible'] == 1
    assert estimate(5, ['?????'], budget=0)['min_reticulations'] == 0
    assert estimate(5, ['?????'], budget=0)['max_reticulations'] == 1


if __name__ == '__main__':
    for n, g in [(5, 3), (5, 4), (6, 5), (6, 6)]:
        compare(n, g)
    repairs()
    robustness()
    print('Switchings, group repair, uncertainty and adversarial recovery passed.')
