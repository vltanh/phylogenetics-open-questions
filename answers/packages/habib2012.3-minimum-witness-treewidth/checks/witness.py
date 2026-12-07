"""Construct a minimum-treewidth positive triplet witness. Labels are 0,...,n-1."""
from itertools import combinations

def scaffold(n):
    if n < 3:
        raise ValueError("the universal ladder needs at least three labels")
    root = ("root", 0)
    bottom = ("b", 0)
    m = n - 2
    left = [("L", i) for i in range(m)]
    right = [("R", i) for i in range(m)]
    hybrids = [("H", i) for i in range(n-1)]
    leaf = [("x", i) for i in range(n)]
    arcs = [(root, left[0]), (root, right[0])]
    bags, links, path = [], [], []
    def bag(nodes, parent=None):
        index = len(bags)
        bags.append(set(nodes))
        if parent is not None:
            links.append((parent, index))
        return index
    anchor = bag([root, left[0], right[0]])
    path.append(bags[anchor])
    for i, (l, r) in enumerate(zip(left, right)):
        h = hybrids[i]
        arcs.extend([(l, h), (r, h), (h, leaf[i])])
        finger = bag([l, r, h], anchor)
        bag([h, leaf[i]], finger)
        path.append({l, r, h, leaf[i]})
        if i+1 < m:
            ln, rn = left[i+1], right[i+1]
            arcs.extend([(l, ln), (r, rn)])
            a = bag([l, r, ln], anchor)
            anchor = bag([r, ln, rn], a)
            path.extend([bags[a], bags[anchor]])
    l, r, h = left[-1], right[-1], hybrids[-1]
    arcs.extend([(r, bottom), (l, h), (bottom, h), (h, leaf[-2]), (bottom, leaf[-1])])
    a = bag([l, r, bottom], anchor)
    b = bag([l, bottom, h], a)
    bag([h, leaf[-2]], b)
    bag([bottom, leaf[-1]], b)
    path.extend([bags[a], {l, bottom, h, leaf[-2]}, {bottom, leaf[-1]}])
    return arcs, bags, links, path

def build(labels, observations):
    """Aho's recursive connected-components test with deterministic binary refinement."""
    if len(labels) == 1:
        return next(iter(labels))
    neighbor = {x: set() for x in labels}
    for a, b, _ in observations:
        neighbor[a].add(b)
        neighbor[b].add(a)
    remaining, parts = set(labels), []
    while remaining:
        todo = [min(remaining)]
        group = set(todo)
        while todo:
            for x in neighbor[todo.pop()] - group:
                group.add(x)
                todo.append(x)
        remaining -= group
        parts.append(group)
    if len(parts) == 1:
        return None
    child = []
    for group in parts:
        restricted = [t for t in observations if all(x in group for x in t)]
        subtree = build(group, restricted)
        if subtree is None:
            return None
        child.append(subtree)
    tree = child[-1]
    for t in reversed(child[:-1]):
        tree = (t, tree)
    return tree

def witness(n, observations):
    observations = tuple(observations)
    if n < 1 or any(len(set(t)) != 3 or any(x not in range(n) for x in t)
                    for t in observations):
        raise ValueError("invalid taxon set or triplet")
    tree = build(set(range(n)), observations)
    if tree is not None:
        return (int(n > 1), tree)
    return (2, scaffold(n))
