"""Exact DISCO variants and bounded-size checks of the rooting lemma."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from random import Random


@dataclass(frozen=True)
class Node:
    left: object
    right: object
    dup: bool = False


def leafset(tree):
    if isinstance(tree, str):
        return {tree[0]}
    return leafset(tree.left) | leafset(tree.right)


def leaves(tree):
    if isinstance(tree, str):
        return {tree}
    return leaves(tree.left) | leaves(tree.right)


def disco(tree, oracle=False):
    emitted = []

    def visit(x):
        if isinstance(x, str):
            return x
        tag = x.dup if oracle else bool(leafset(x.left) & leafset(x.right))
        left = visit(x.left)
        right = visit(x.right)
        if not tag:
            return Node(left, right)
        if len(leafset(left)) <= len(leafset(right)):
            emitted.append(left)
            return right
        emitted.append(right)
        return left

    emitted.append(visit(tree))
    assert set().union(*(leaves(t) for t in emitted)) == leaves(tree)
    assert sum(len(leaves(t)) for t in emitted) == len(leaves(tree))
    assert all(len(leaves(t)) == len(leafset(t)) for t in emitted)
    return emitted


def graph(tree, suppress_root=True):
    edges = defaultdict(set)
    next_id = 0

    def branch(a, b):
        edges[a].add(b)
        edges[b].add(a)

    def descend(x):
        nonlocal next_id
        if isinstance(x, str):
            return x
        i = next_id
        next_id += 1
        branch(i, descend(x.left))
        branch(i, descend(x.right))
        return i

    root = descend(tree)
    if suppress_root and root in edges:
        a, b = edges.pop(root)
        edges[a].remove(root)
        edges[b].remove(root)
        branch(a, b)
    return edges


def reroot(edges, a, b):
    def branch(x, parent):
        remaining = edges[x] - {parent}
        if not remaining:
            return x
        children = sorted(remaining, key=str)
        return Node(*(branch(c, x) for c in children))

    return Node(branch(a, b), branch(b, a))


def splits(tree):
    edges = graph(tree)
    tip_specs = leafset(tree)
    result = set()
    for start, adj in edges.items():
        for end in adj:
            if str(start) >= str(end):
                continue
            visited = {end}
            pending = [start]
            side = set()
            while pending:
                v = pending.pop()
                if v in visited:
                    continue
                visited.add(v)
                if isinstance(v, str):
                    side.add(v[0])
                pending.extend(edges[v] - visited)
            other = tip_specs - side
            if len(side) >= 2 and len(other) >= 2:
                result.add(tuple(sorted(("".join(sorted(side)), "".join(sorted(other))))))
    return result


def restrict(tree, q):
    if isinstance(tree, str):
        return tree if tree[0] in q else None
    l, r = restrict(tree.left, q), restrict(tree.right, q)
    if l is None:
        return r
    if r is None:
        return l
    return Node(l, r)


def count_four(outputs):
    counts = Counter()
    for t in outputs:
        if len(leafset(t)) == 4:
            quartet, = splits(t)
            counts[quartet] += 1
    return counts


def reciprocal_example(i=1):
    return Node(Node(f"a{i}", f"c{i}"), Node(f"b{i}", f"d{i}"), dup=True)


def false_root_examples():
    true_split, wrong_split = ("ab", "cd"), ("ac", "bd")
    complete = Node(Node("a0", "b0"), Node("c0", "d0"))
    reciprocal = reciprocal_example()
    assert not count_four(disco(reciprocal, oracle=True))
    assert count_four(disco(reciprocal)) == {wrong_split: 1}

    family = Node(complete, reciprocal, dup=True)
    assert count_four(disco(family, oracle=True)) == {true_split: 1}
    edges = graph(family)
    neighbor, = edges["a0"]
    wrong_root = reroot(edges, "a0", neighbor)
    assert count_four(disco(wrong_root)) == {wrong_split: 1}

    for size in (2, 5, 16, 32):
        rich = reciprocal_example()
        for i in range(2, size+1):
            rich = Node(rich, reciprocal_example(i), dup=True)
        assert count_four(disco(rich)) == {wrong_split: size}
        assert not count_four(disco(rich, oracle=True))

    coverage = Fraction(2, 5)
    assert coverage - 2*(coverage/2) == 0
    cap = coverage/(coverage+1)
    assert (1-cap)*coverage-cap == 0


def duplication_family(species, num_dup, rng, counter):
    if num_dup and (isinstance(species, str) or rng.randrange(3) == 0):
        n_left = rng.randrange(num_dup)
        return Node(duplication_family(species, n_left, rng, counter),
                    duplication_family(species, num_dup-1-n_left, rng, counter), dup=True)
    if isinstance(species, str):
        counter[species] += 1
        return f"{species}{counter[species]}"
    n_left = rng.randrange(num_dup+1)
    return Node(duplication_family(species.left, n_left, rng, counter),
                duplication_family(species.right, num_dup-n_left, rng, counter))


def nesting(items):
    if len(items) == 1:
        return items[0]
    mid = len(items)//2
    return Node(nesting(items[:mid]), nesting(items[mid:]))


def no_loss_tests():
    rng = Random(499)
    cases = 0
    for size in (4, 5, 6):
        for _ in range(32):
            taxa = list("abcdef"[:size])
            rng.shuffle(taxa)
            true = nesting(taxa)
            family = duplication_family(true, rng.randrange(5), rng, Counter())
            edges = graph(family)
            for v, neighbors in edges.items():
                for w in neighbors:
                    if str(v) >= str(w):
                        continue
                    outputs = disco(reroot(edges, v, w))
                    assert any(leafset(out) == set(taxa) for out in outputs)
                    for out in outputs:
                        for q in combinations(sorted(leafset(out)), 4):
                            assert splits(restrict(out, q)) == splits(restrict(true, q))
                    cases += 1
    return cases


if __name__ == "__main__":
    false_root_examples()
    print(f"Verified both error constructions, 4 amplification factors, "
          f"and {no_loss_tests()} arbitrary no-loss rootings.")
