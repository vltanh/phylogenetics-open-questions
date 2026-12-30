"""Enumerate Kingman mergers on small ladder species trees using exact rationals."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import independent_graph_check as graph
import verify_statistics as stats


@lru_cache(None)
def counts(k, length):
    """Pure death probabilities at length * log(2). None denotes the root tail."""
    if k < 2:
        return {k: F(1)}
    if length is None:
        return {1: F(1)}
    result = {}
    for j in range(1, k+1):
        rates = [comb(i, 2) for i in range(j, k+1)]
        result[j] = prod(rates[1:]) * sum(
            F(1, 2**(length*r) * prod(t-r for t in rates if t != r)) for r in rates)
    assert min(result.values()) >= 0 and sum(result.values()) == 1
    return result


def ascend(law, length, tags):
    """Track only the current blocks and which of the target clades formed."""
    out = defaultdict(F)
    for (blocks, seen), mass in law.items():
        weights = counts(len(blocks), length)
        current = {(blocks, seen): mass}
        for k in range(len(blocks), min(weights)-1, -1):
            nxt = defaultdict(F)
            for (parts, flags), val in current.items():
                out[parts, flags] += val * weights.get(k, 0)
                if k <= min(weights):
                    continue
                for a, b in combinations(parts, 2):
                    joined = a | b
                    key = (parts - {a,b}) | {joined}
                    nxt[key, flags | (tags & {joined})] += val / comb(k, 2)
            current = nxt
    assert sum(out.values()) == 1
    return {key: val for key, val in out.items() if val}


def cherry_law(tree, r):
    leaves = frozenset(v for v in tree if tree.nodes[v]['label'])
    ax, bx = frozenset(('a','x')), frozenset(('b','x'))
    tags = frozenset((ax, bx, leaves-ax, leaves-bx))

    def visit(v):
        initial = frozenset([frozenset([v])]) if v in leaves else frozenset()
        state = {(initial, frozenset()): F(1)}
        for w in tree.successors(v):
            other = ascend(visit(w), tree[v][w]['w'], tags)
            combined = defaultdict(F)
            for (a, u), x in state.items():
                for (b, z), y in other.items():
                    combined[a | b, u | z] += x*y
            state = combined
        return state

    final = ascend(visit(f'R{r-1}'), None, tags)
    result = [[F(0)]*3 for _ in range(2)]
    for (parts, flags), probability in final.items():
        assert parts == {leaves}
        for unrooted, law in enumerate(result):
            a = ax in flags or bool(unrooted and leaves-ax in flags)
            b = bx in flags or bool(unrooted and leaves-bx in flags)
            assert not (a and b)
            law[1 if a else 2 if b else 0] += probability
    return result


def check_cherries():
    for r in range(1, 5):
        e = F(1, 2**r)
        totals = [[[F(0)]*3 for _ in range(2)] for _ in range(2)]
        for swap in (False, True):
            base = graph.make_graph(r, swap)
            for bits in product([False, True], repeat=r):
                source = max((i+1 for i, bit in enumerate(bits) if not bit), default=0)
                for unrooted, p in enumerate(cherry_law(graph.choose(base, r, bits), r)):
                    assert sum(p) == 1
                    if source > 1:
                        assert p[1] + p[2] <= 2*F(5,16)**(source-1)
                    for i, x in enumerate(p):
                        totals[swap][unrooted][i] += e*x
        for p, q in zip(*totals):
            assert p == [q[0], q[2], q[1]]
            assert p[1]-p[2] == e/2
            assert p[1]+p[2] <= 16*e/3
            for eta in (0, e, F(1,2), F(9,10), 1):
                a, b = [[(1-eta)*x+F(eta,3) for x in row] for row in (p,q)]
                signal = (1-eta)**2*e**2/(e+eta)
                for m in (0,1,3,8):
                    risk, _ = stats.exact_risk(a, b, m)
                    assert (1-F(6,5)*m*signal)/4 <= risk <= (1-F(3,128)*signal)**m/2
                    dated, _ = stats.exact_risk((1-e/2, e/2, 0), (1-e/2, 0, e/2), m)
                    assert dated == (1-e/2)**m/2
            print('level', r, 'cherry report in order other, ax, bx:', *(str(x) for x in p))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run the tests with assertions enabled')
    graph.main()
    stats.main()
    check_cherries()
