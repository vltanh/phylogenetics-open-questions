"""Exact finite-history reference scorer for the paper and Lean model.

The structural network chart has ranked D/T/H event vertices,
labelled sampled tips and a pair of donor feet per H event.
"""
from fractions import Fraction as F
from itertools import combinations
from math import comb, isfinite, log


def count_law(t, theta):
    theta = F(theta)
    if t < 0 or theta <= 0:
        raise ValueError("t must be nonnegative and theta positive")
    p = [F(1)]
    for n in range(t):
        q = [F(0)] * (n + 2)
        for h, value in enumerate(p):
            q[h] += F(n, 1) / (n + theta) * value
            q[h + 1] += theta / (n + theta) * value
        p = q
    return p


def transitions(d, t, a, theta):
    if d < 1 or t < 0 or a <= 0 or theta <= 0:
        raise ValueError("at least one diploid and positive rates required")
    q = a * comb(d, 2) + 2 * comb(t, 2) + theta * t
    if (d, t) == (1, 0):
        return
    for i in range(comb(d, 2)):
        yield ('D', i), (d - 1, t), a / q
    for i in range(comb(t, 2)):
        yield ('T', i), (d, t - 1), F(2) / q
    for i in range(t):
        yield ('H', i), (d + 2, t - 1), theta / q


def enumerate_histories(d, t, a=F(3, 2), theta=F(2, 3)):
    a, theta = F(a), F(theta)
    if d < 1 or t < 0 or a <= 0 or theta <= 0:
        raise ValueError('expected a positive D count, nonnegative T count and positive rates')
    if (d, t) == (1, 0):
        yield (), F(1)
        return
    for event, (dd, tt), p in transitions(d, t, a, theta):
        for tail, w in enumerate_histories(dd, tt, a, theta):
            yield (event,) + tail, p * w


def graph_from_history(d, t, history):
    """Return immutable ranked records with unordered pairs of ordinary children."""
    if any(type(n) is not int or n < 0 for n in (d, t)) or d + t == 0:
        raise ValueError('expected a nonempty labelled sample')
    active_d = [f'd{i}' for i in range(d)]
    active_t = [f't{i}' for i in range(t)]
    records = []
    for rank, (kind, code) in enumerate(history):
        if type(code) is not int:
            raise ValueError('expected an integer event index')
        if kind in ('D', 'T'):
            active = active_d if kind == 'D' else active_t
            choices = list(combinations(range(len(active)), 2))
            if not 0 <= code < len(choices):
                raise ValueError('invalid pair code')
            i, j = choices[code]
            children = tuple(sorted((active[i], active[j])))
            node = f'{kind.lower()}@{rank}'
            records.append((kind, rank, node, children))
            active[:] = sorted([x for k, x in enumerate(active) if k not in (i, j)] + [node])
        elif kind == 'H':
            if not 0 <= code < len(active_t):
                raise ValueError('invalid T code')
            child = active_t.pop(code)
            node = f'h@{rank}'
            records.append((kind, rank, node, (child,)))
            active_d[:] = sorted(active_d + [f'f@{rank}:0', f'f@{rank}:1'])
        else:
            raise ValueError('unknown event')
    if len(active_d) != 1 or active_t:
        raise ValueError('incomplete history')
    return tuple(records), active_d[0]


def history_from_graph(d, t, graph):
    """Chronological inverse. Distinct nonterminal ranks fix every nonterminal vertex."""
    active_d = [f'd{i}' for i in range(d)]
    active_t = [f't{i}' for i in range(t)]
    history = []
    records, root = graph
    for expected, (kind, rank, node, children) in enumerate(records):
        if rank != expected:
            raise ValueError('ranks must be consecutive')
        if kind in ('D', 'T'):
            active = active_d if kind == 'D' else active_t
            pair = tuple(sorted(active.index(x) for x in children))
            code = list(combinations(range(len(active)), 2)).index(pair)
            active[:] = sorted([x for k, x in enumerate(active) if k not in pair] + [node])
        else:
            code = active_t.index(children[0])
            active_t.pop(code)
            active_d[:] = sorted(active_d + [f'f@{rank}:0', f'f@{rank}:1'])
        history.append((kind, code))
    if active_d != [root] or active_t:
        raise ValueError('root mismatch')
    if graph_from_history(d, t, history) != graph:
        raise ValueError("graph is outside the canonical ranked chart")
    return tuple(history)


def unmarked_key(graph):
    records, root = graph
    def erase(x):
        return 'h@' + x[2:].split(':')[0] if x.startswith('f@') else x
    return (tuple((kind, rank, node, tuple(sorted(erase(x) for x in kids)))
                  for kind, rank, node, kids in records), root)


def donor_parents(graph):
    pairs = {}
    records, _ = graph
    for kind, rank, node, kids in records:
        if kind == 'H':
            pairs[rank] = [None, None]
    for kind, rank, node, kids in records:
        for child in kids:
            if child.startswith('f@'):
                h, side = child[2:].split(':')
                pairs[int(h)][int(side)] = rank
    if any(None in p for p in pairs.values()):
        raise ValueError('donor foot lacking parent')
    return pairs


def marking_multiplicity(graph):
    return 2 ** sum(a != b for a, b in donor_parents(graph).values())


def log_density(d, t, history, gaps, a, theta, scale=1, unmarked=False, target=None):
    """Normalized density in chronological gaps with an optional count distribution.

    target is a length-(t+1) probability list. The density includes all dimension
    constants. A reversible jump also requires proposal probabilities and a Jacobian.
    """
    if d < 1 or t < 0:
        raise ValueError('at least one diploid and a nonnegative T count are required')
    if not all(isfinite(x) and x > 0 for x in (a, theta, scale)) or len(gaps) != len(history):
        raise ValueError('positive parameters and one gap per event required')
    dd, tt = d, t
    value = 0.0
    for (kind, code), gap in zip(history, gaps):
        if type(code) is not int or kind not in ('D', 'T', 'H'):
            raise ValueError('invalid event')
        if not isfinite(gap) or gap <= 0:
            raise ValueError('strict positive gaps required')
        q = a * comb(dd, 2) + 2 * comb(tt, 2) + theta * tt
        rate = {'D': a, 'T': 2, 'H': theta}[kind]
        if kind == 'D':
            if not 0 <= code < comb(dd, 2): raise ValueError('invalid D event')
            dd -= 1
        elif kind == 'T':
            if not 0 <= code < comb(tt, 2): raise ValueError('invalid T event')
            tt -= 1
        else:
            if not 0 <= code < tt: raise ValueError('invalid H event')
            dd += 2
            tt -= 1
        value += log(scale * rate) - scale * q * gap
    if (dd, tt) != (1, 0):
        raise ValueError('incomplete history')
    if unmarked:
        value += log(marking_multiplicity(graph_from_history(d, t, history)))
    if target is not None:
        if len(target) != t + 1 or any(x < 0 for x in target) or sum(target) != 1:
            raise ValueError('target must be normalized on 0,...,t')
        if t > 0 and target[0] != 0:
            raise ValueError('H=0 is unavailable with tetraploid tips')
        h = sum(kind == 'H' for kind, _ in history)
        if target[h] == 0:
            return float('-inf')
        value += log(target[h]) - log(count_law(t, theta)[h])
    return value
