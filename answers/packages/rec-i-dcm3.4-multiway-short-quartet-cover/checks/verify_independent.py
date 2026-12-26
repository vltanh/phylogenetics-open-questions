"""Exact open-component oracle for interleaved guide-tree vertex labels."""

from collections import deque
from functools import lru_cache
from random import Random
import subprocess
import sys


def make_tree(leaves, rng, equal):
    edges = [(0, leaves), (1, leaves), (2, leaves)]
    for leaf in range(3, leaves):
        u, v = edges.pop(rng.randrange(len(edges)))
        middle = leaves + leaf - 2
        edges.extend(((u, middle), (v, middle), (middle, leaf)))
    permutation = list(range(2 * leaves - 2))
    rng.shuffle(permutation)
    rng.shuffle(edges)
    return [(permutation[u], permutation[v], 0 if equal else rng.randrange(12)) for u, v in edges]


def reconstruct_bags(n, edges):
    graph = [[] for _ in range(n)]
    for a, b, length in edges:
        graph[a].append((b, length))
        graph[b].append((a, length))
    tips = {v for v, neighbors in enumerate(graph) if len(neighbors) == 1}
    root = min(tips)
    representatives = {}
    for v in range(n):
        if v in tips:
            representatives[v] = {v}
            continue
        winners = set()
        for neighbor, length in graph[v]:
            candidates = deque([(neighbor, v, length)])
            winner = None
            while candidates:
                u, parent, distance = candidates.popleft()
                if u in tips:
                    key = (distance, u)
                    winner = key if winner is None else min(winner, key)
                else:
                    candidates.extend((w, u, distance + cost) for w, cost in graph[u] if w != parent)
            winners.add(winner[1])
        representatives[v] = winners

    parent = {root: root}
    work = deque([root])
    extra = n
    children = {u: [] for u in range(n)}
    while work:
        u = work.popleft()
        for v, _ in graph[u]:
            if v in parent:
                continue
            parent[v] = u
            work.append(v)
            if u in tips or v in tips:
                children[u].append(v)
            else:
                children[u].append(extra)
                children[extra] = [v]
                representatives[extra] = representatives[u] | representatives[v]
                extra += 1
    return root, children, representatives, tips


def open_component_optimum(root, children, bags, cap):
    @lru_cache(None)
    def solve(top):
        best = len(children) + 1
        stack = [(frozenset({top}), frozenset(bags[top]), frozenset(children[top]))]
        seen = set()
        while stack:
            vertices, labels, frontier = stack.pop()
            if vertices in seen:
                continue
            seen.add(vertices)
            best = min(best, 1 + sum(solve(v) for v in frontier))
            for v in frontier:
                larger = labels | bags[v]
                if len(larger) <= cap:
                    stack.append((vertices | {v}, larger, (frontier - {v}) | set(children[v])))
        return best
    return solve(root)


def verify_cover(binary, edges, cap):
    n = len(edges) + 1
    root, children, bags, tips = reconstruct_bags(n, edges)
    lines = [f"{n} {cap}", *(f"{u} {v} {w}" for u, v, w in edges)]
    record = subprocess.check_output([binary], input="\n".join(lines) + "\n", text=True).splitlines()
    _, total_tips, count, largest, total_entries, repeated = record[0].split()
    count = int(count)
    disks = {}
    cuts = set()
    for line in record[1:]:
        tag, top, *entries = line.split()
        values = list(map(int, entries))
        if tag == "D":
            assert len(values) == len(set(values))
            disks[int(top)] = set(values)
        else:
            assert tag == "C" and len(values) == 1
            cuts.add((int(top), values[0]))

    assert count == len(disks) == open_component_optimum(root, children, bags, cap)
    assert int(total_tips) == len(tips)
    assert int(largest) == max(map(len, disks.values())) <= cap
    assert int(total_entries) == sum(map(len, disks.values())) == len(tips) + int(repeated)
    assert len(cuts) == count - 1 and int(repeated) <= 3 * len(cuts)
    assert set.union(*disks.values()) == tips
    assert all(any(bag <= disk for disk in disks.values()) for bag in bags.values())

    reconstructed = {}
    stack = [(root, root)]
    while stack:
        vertex, disk_id = stack.pop()
        reconstructed.setdefault(disk_id, set()).update(bags[vertex])
        stack.extend((child, child if (vertex, child) in cuts else disk_id)
                     for child in children[vertex])
    assert reconstructed == disks


def verify_edge_lexing(binary):
    maximum = 2 ** 64 - 1
    edges = [(0, 4, maximum), (1, 4, 0), (4, 5, 0), (2, 5, 0), (3, 5, 0)]
    verify_cover(binary, edges, 4)
    lines = ["6 4", *(f"{u} {v} {w}" for u, v, w in edges)]
    for extras in ("0 2 0\n", "unexpected\n"):
        text = "\n".join(lines) + "\n" + extras
        result = subprocess.run([binary], input=text, text=True, capture_output=True)
        assert result.returncode != 0 and not result.stdout
    invalid = "\n".join(lines).replace("1 4 0", "1 4 1")
    result = subprocess.run([binary], input=invalid, text=True, capture_output=True)
    assert result.returncode != 0 and "exceeds uint64_t" in result.stderr


if __name__ == "__main__":
    binary = sys.argv[1]
    rng = Random(1420)
    for n in (7, 8, 9):
        for case in range(4):
            edges = make_tree(n, rng, equal=(case == 0))
            for cap in (4, 5, 7):
                verify_cover(binary, edges, cap)
    verify_edge_lexing(binary)
    print("PASS: independent open-component optimization, interleaved labels and edge input limits")
