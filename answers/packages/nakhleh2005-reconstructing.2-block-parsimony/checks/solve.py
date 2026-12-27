"""Exact shared-display optimization with a compressed word alphabet."""

from itertools import product

from network import Block, Result


def compress(data):
    """Group columns up to a permutation, and decode the original symbols."""
    index, weights, decode = {}, [], []
    p = data.p
    for col, w in zip(data.columns, data.weights):
        common = (1 << p) - 1
        for mask in col:
            common &= mask
        if common:
            decode.append((None, common.bit_length() - 1))
            continue
        order = sorted(range(p), key=lambda a: tuple(mask >> a & 1 for mask in col))
        canonical = tuple(sum(((mask >> a) & 1) << j for j, a in enumerate(order))
                          for mask in col)
        if canonical not in index:
            index[canonical] = len(index)
            weights.append(0)
        j = index[canonical]
        weights[j] += w
        decode.append((j, order))

    def expand(entry):
        return tuple(code if j is None else code[entry[j]] for j, code in decode)

    return Block(p, tuple(index), tuple(weights)), expand


def transfer(values, p, weights):
    """Min-plus transform in lexicographic word order."""
    out = values.copy()
    stride = 1
    for w in reversed(weights):
        for base in range(0, len(out), p * stride):
            for start in range(base, base + stride):
                fibre = range(start, start + p * stride, stride)
                limit = w + min(out[j] for j in fibre)
                for j in fibre:
                    out[j] = min(out[j], limit)
        stride *= p
    assert stride == len(out)
    return out


def add(target, message):
    for j, term in enumerate(message):
        target[j] += term


def exact(net, data, forced=None):
    """Minimize on one block with optional fixed reticulation choices."""
    forced = forced or {}
    net.check_forced(forced)
    data.check(net)
    compact, expand = compress(data)
    cols, w, p = compact.columns, compact.weights, compact.p
    words = list(product(range(p), repeat=len(w)))
    indices = range(len(words))
    penalty = 1 + len(net.V) * sum(w)
    table = [[0 if all(col[v] >> a & 1 for col, a in zip(cols, x))
              else penalty for x in words] for v in net.V]

    def peel(nodes, choice):
        local = {v: table[v].copy() for v in nodes}
        for i in range(len(nodes) - 1, 0, -1):
            v = nodes[i]
            u = net.parent(v, choice.get(v, 0))
            add(local[u], transfer(local[v], p, w))
        return local

    selected = {}
    for b, nodes in reversed(net.parts.items()):
        best = [None] * len(indices)
        selected[b] = [None] * len(indices)
        for choice in net.choices(nodes, forced):
            row = peel(nodes, choice)[b]
            message = transfer(row, p, w) if b else [min(row)] * len(indices)
            for j, price in enumerate(message):
                if best[j] is None or price < best[j]:
                    best[j] = price
                    selected[b][j] = choice
        if b:
            add(table[net.parent(b, 0)], best)
        else:
            score = best[0]

    bits = [0] * len(net.V)
    state = {}
    for b, nodes in net.parts.items():
        j = state[net.parent(b, 0)] if b else 0
        choice = selected[b][j]
        local = peel(nodes, choice)
        for v in nodes:
            bits[v] = choice.get(v, 0)
            if v:
                x = words[state[net.parent(v, bits[v])]]
                state[v] = min(indices, key=lambda i: local[v][i] + compact.distance(x, words[i]))
            else:
                state[v] = min(indices, key=local[v].__getitem__)
    labels = tuple(expand(words[state[v]]) for v in net.V)
    return Result(score, tuple(bits), labels).check(net, data, forced)


def partition(net, data, blocks, solver=exact):
    """A private display per prescribed block, which may be noncontiguous."""
    blocks = [tuple(indices) for indices in blocks]
    assert sorted(i for part in blocks for i in part) == list(range(len(data.columns)))
    results = tuple(solver(net, data.take(indices)) for indices in blocks)
    return sum(r.cost for r in results), results
