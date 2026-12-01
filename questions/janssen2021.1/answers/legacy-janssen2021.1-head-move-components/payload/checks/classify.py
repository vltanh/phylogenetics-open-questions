"""Exact component test for binary rooted networks with one reticulation.

Input JSON has two objects N and M, each with `edges: [[u,v],...]` and
`labels: {vertex: taxon}`. Vertices are integers, root is 0, taxa are strings.
Only the standard library is used. The proof draft does not certify this code.
"""
from collections import defaultdict, deque
import json
import sys


def validate(data):
    edges = [tuple(e) for e in data['edges']]
    labels = {int(v): str(x) for v, x in data['labels'].items()}
    if len(edges) != len(set(edges)):
        raise ValueError('parallel arcs are not allowed')
    if any(len(e) != 2 or any(not isinstance(v, int) for v in e) for e in edges):
        raise ValueError('each arc must have two integer endpoints')
    if any(u == v for u, v in edges):
        raise ValueError('loops are not allowed')
    ch, pa = defaultdict(list), defaultdict(list)
    for u, v in edges:
        ch[u].append(v)
        pa[v].append(u)
    vertices = set(ch) | set(pa)
    if 0 not in vertices or pa[0] or len(ch[0]) != 1:
        raise ValueError('root 0 must have indegree zero and outdegree one')
    if set(labels) != {v for v in vertices if not ch[v]}:
        raise ValueError('labels must be exactly the leaves')
    if len(set(labels.values())) != len(labels) or len(labels) < 2:
        raise ValueError('at least two distinct taxon labels are required')
    if any((len(pa[v]), len(ch[v])) not in {(1, 0), (1, 2), (2, 1)}
           for v in vertices - {0}):
        raise ValueError('the input is not binary')
    retics = [v for v in vertices if len(pa[v]) == 2]
    if len(retics) != 1:
        raise ValueError('exactly one reticulation is required')
    degree = {v: len(pa[v]) for v in vertices}
    q = deque([0]); seen = set()
    while q:
        v = q.popleft(); seen.add(v)
        for w in ch[v]:
            degree[w] -= 1
            if degree[w] == 0:
                q.append(w)
    if seen != vertices:
        raise ValueError('the input must be a rooted connected DAG')
    return edges, labels, ch, pa, retics[0]


def signature(data, rank=None):
    _, labels, ch, pa, retic = validate(data)
    if rank is None:
        rank = {x: i for i, x in enumerate(sorted(labels.values()))}
    if set(rank) != set(labels.values()):
        raise ValueError('the two networks must have the same taxon set')

    def path_to_root(v):
        path = [v]
        while v != 0:
            v = pa[v][0]
            path.append(v)
        return path

    a, b = pa[retic]
    common = set(path_to_root(b))
    top = next(v for v in path_to_root(a) if v in common)
    descendants = set(); todo = [top]
    while todo:
        v = todo.pop()
        if v in descendants:
            continue
        descendants.add(v)
        todo.extend(ch[v])
    hidden = tuple(sorted(rank[x] for v, x in labels.items() if v in descendants))

    # Order each pair of exterior children by its least taxon; the hole has rank -1.
    # Unlike recursive tuple concatenation, the final preorder code is built once.
    root = ch[0][0]
    minimum, ordered = {}, {}
    stack = [(root, False)]
    while stack:
        v, ready = stack.pop()
        if v == top:
            minimum[v] = -1
        elif v in labels:
            minimum[v] = rank[labels[v]]
        elif ready:
            ordered[v] = sorted(ch[v], key=minimum.__getitem__)
            minimum[v] = minimum[ordered[v][0]]
        else:
            stack.append((v, True))
            stack.extend((w, False) for w in ch[v])
    tokens = []; stack = [root]
    while stack:
        v = stack.pop()
        if v == top:
            tokens.append(('hole', 0))
        elif v in labels:
            tokens.append(('leaf', rank[labels[v]]))
        else:
            tokens.append(('fork', 0))
            stack.extend(reversed(ordered[v]))
    return tuple(tokens), hidden


def same_component(first, second):
    _, labels, *_ = validate(first)
    rank = {x: i for i, x in enumerate(sorted(labels.values()))}
    return signature(first, rank) == signature(second, rank)


if __name__ == '__main__':
    data = json.load(sys.stdin)
    try:
        answer = same_component(data['N'], data['M'])
    except (KeyError, TypeError, ValueError) as exc:
        print(json.dumps({'error': str(exc)}))
        raise SystemExit(2)
    print(json.dumps({'same_component': answer}))
