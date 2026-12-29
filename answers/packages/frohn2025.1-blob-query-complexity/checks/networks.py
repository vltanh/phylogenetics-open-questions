"""Cross-check rooted-network bridge queries, switchings and adaptive programs."""

import argparse
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import subprocess

from reconstruct import Reconstructor, split, tree_splits
from scan import Scan, budget, distances, entry
from stress import balanced, caterpillar, leaf_distances, quartet, relocation_family
from verify import binary_trees, quartet_from_splits

ROOT = Path(__file__).resolve().parents[1]


def directed_reach(edges, start):
    seen = {start}
    todo = [start]
    while todo:
        u = todo.pop()
        for a, b in edges:
            if a == u and b not in seen:
                seen.add(b)
                todo.append(b)
    return seen


def generate(rng, n, reticulations):
    """Add an acyclic hybrid arc between subdivision points."""
    nodes = list(range(n))
    edges = set()
    fresh = n
    while len(nodes) > 1:
        a, b = rng.sample(nodes, 2)
        nodes.remove(a)
        nodes.remove(b)
        edges.update(((fresh, a), (fresh, b)))
        nodes.append(fresh)
        fresh += 1
    root = nodes[0]
    for _ in range(reticulations):
        pairs = list(permutations(sorted(edges), 2))
        rng.shuffle(pairs)
        for (a, b), (u, v) in pairs:
            if a not in directed_reach(edges, v):
                break
        else:
            raise AssertionError("No acyclic insertion")
        s, t = fresh, fresh + 1
        fresh += 2
        edges.difference_update(((a, b), (u, v)))
        edges.update(((a, s), (s, b), (u, t), (t, v), (s, t)))
    return root, edges


def bridges(root, edges, taxa):
    """Keep ancestors, delete each arc, and test undirected connectivity."""
    taxa = set(taxa)
    active = set()
    todo = list(taxa)
    while todo:
        v = todo.pop()
        for u, w in edges:
            if w == v and (u, w) not in active:
                active.add((u, w))
                todo.append(u)
    adjacency = {}
    for u, v in active:
        adjacency.setdefault(u, set()).add(v)
        adjacency.setdefault(v, set()).add(u)
    answers = set()
    for a, b in active:
        adjacency[a].remove(b)
        adjacency[b].remove(a)
        seen = {root}
        todo = [root]
        while todo:
            v = todo.pop()
            for w in adjacency[v] - seen:
                seen.add(w)
                todo.append(w)
        adjacency[a].add(b)
        adjacency[b].add(a)
        if taxa & seen and taxa - seen:
            answers.add(split(taxa & seen, taxa - seen))
    return answers


def switchings(edges):
    incoming = {}
    for u, v in sorted(edges):
        incoming.setdefault(v, []).append((u, v))
    yield from product(*incoming.values())


def oriented(splits):
    return sorted({sum(1 << v for v in side) for pair in splits for side in pair})


def fixture(n, oracle, all_sides):
    """Encode the externally derived oracle and target for the Lean executable."""
    answers = ["0"] * n ** 4
    for a, b, c, d in permutations(range(n), 4):
        result = oracle(a, b, c, d)
        if result:
            side = next(s for s in result if a in s)
            mate = next(iter(side - {a}))
            answers[((a * n + b) * n + c) * n + d] = str((a, b, c, d).index(mate))
    return " ".join(map(str, (n, "".join(answers), *oriented(all_sides))))


def check(taxa, oracle, expected, full=True):
    n = len(taxa)
    scan = Scan(oracle)
    result = scan.reconstruct(taxa)
    assert tree_splits(result) == expected
    assert scan.calls <= budget(n)
    assert all(len(ns) >= 3 if u < 0 else len(ns) == 1 for u, ns in result.items())
    if full:
        original = Reconstructor(oracle)
        assert tree_splits(original.reconstruct(taxa)) == expected
        assert original.calls <= 14 * n * n
        dist = distances(result)
        for q in combinations(taxa, 4):
            qset = set(q)
            unresolved = not any(len(qset & s) == 2 for pair in expected for s in pair)
            assert entry(dist, *q) == unresolved
    return scan


def network_tests(rng):
    for n in range(2, 9):
        labels = list(range(n))
        for h in range(5):
            for _ in range(2):
                root, edges = generate(rng, n, h)
                full = bridges(root, edges, labels)
                expected = {pair for pair in full if all(len(s) > 1 for s in pair)}
                trees = list(switchings(edges))
                assert len(trees) == 2 ** h
                assert full == set.intersection(*(bridges(root, t, labels) for t in trees))
                table = {}
                for q in combinations(labels, 4):
                    local = bridges(root, edges, q)
                    assert local == set.intersection(*(bridges(root, t, q) for t in trees))
                    answer = [pair for pair in local if all(len(s) == 2 for s in pair)]
                    assert len(answer) <= 1
                    table[frozenset(q)] = answer[0] if answer else None

                def oracle(*q):
                    return table[frozenset(q)]

                for order in (labels, rng.sample(labels, n)):
                    check(order, oracle, expected)
                yield fixture(n, oracle, full)


def columns(n, a, b, reduced):
    """Double rails for the unresolved reference or the pair {a, b}."""
    groups = {i: {j for j in range(n) if (a if j == b else j) == i} for i in range(n)}
    positions = [i for i in groups if groups[i] or not reduced]
    edges = set()
    root = 5 * n
    for side in (1, 2):
        previous = root
        for i in positions:
            v = n * side + i
            edges.update(((previous, v), (v, 3 * n + i)))
            previous = v
        if reduced:
            # Suppress the last rail vertex.
            edges.remove((n * side + positions[-2], previous))
            edges.remove((previous, 3 * n + positions[-1]))
            edges.add((n * side + positions[-2], 3 * n + positions[-1]))
    for i in positions:
        if reduced and len(groups[i]) == 1:
            edges.add((3 * n + i, next(iter(groups[i]))))
        else:
            edges.add((3 * n + i, 4 * n + i))
            edges.update((4 * n + i, j) for j in groups[i])
    return root, edges


def lower_tests():
    for n in (4, 5, 7):
        labels = list(range(n))
        for a, b in [(0, 0), *permutations(labels, 2)]:
            pair = {a, b}
            expected = set() if a == b else {split(pair, set(labels) - pair)}
            full = expected | {split([x], set(labels) - {x}) for x in labels}

            def oracle(*q):
                if a != b and pair <= set(q):
                    return split(pair, set(q) - pair)
                return None

            for reduced in (False, True):
                root, edges = columns(n, a, b, reduced)
                assert bridges(root, edges, labels) == full
                for q in combinations(labels, 4):
                    local = bridges(root, edges, q)
                    answer = {s for s in local if all(len(side) == 2 for side in s)}
                    assert answer == ({oracle(*q)} if oracle(*q) else set())
            check(labels, oracle, expected)
            yield fixture(n, oracle, full)


def family_tests(rng):
    for n in range(4, 6):
        trees = list(binary_trees(n))
        labels = list(range(n))
        for size in (1, 2, 3):
            for family in combinations(trees, size):
                all_splits = [tree_splits(t) for t in family]
                expected = set.intersection(*all_splits)

                def oracle(*q):
                    a = {quartet_from_splits(s, q) for s in all_splits}
                    return next(iter(a)) if len(a) == 1 else None

                check(rng.sample(labels, n), oracle, expected)
                leaves = {split([x], set(labels) - {x}) for x in labels}
                yield fixture(n, oracle, expected | leaves)


def stress(rng):
    for n in (16, 64, 128):
        labels = list(range(n))
        for trees in ([caterpillar(n)], [balanced(n)], relocation_family(n)):
            sources = [leaf_distances(t, n) for t in trees]

            def oracle(*q):
                answers = {quartet(d, *q) for d in sources}
                return next(iter(answers)) if len(answers) == 1 else None

            expected = set.intersection(*(tree_splits(t) for t in trees))
            direct = check(labels, oracle, expected, full=False)
            check(rng.sample(labels, n), oracle, expected, full=False)
            if len(trees) == 2:
                assert direct.contractions == n - 5
        star = check(labels, lambda *_: None, set(), full=False)
        assert star.calls > 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true",
                        help="Test the native blob-smoke program built by Lake")
    args = parser.parse_args()
    rng = Random(20261228)
    lines = [*network_tests(rng), *family_tests(rng), *lower_tests()]
    stress(rng)
    print("PASS active-arc bridges, switching intersections, pair witnesses, adjacency updates and B entries")
    if args.lean:
        subprocess.run([ROOT / "lean/.lake/build/bin/blob-smoke"], check=True,
                       text=True, input="\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
