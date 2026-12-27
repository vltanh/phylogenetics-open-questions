"""Compare the C++ cover to direct nearest leaves and exhaustive edge cuts."""

import argparse
import itertools
import random
import subprocess
import sys


def lex_short_bags(n, edges):
    graph = [[] for _ in range(2 * n - 2)]
    for u, v, weight in edges:
        graph[u].append((v, weight))
        graph[v].append((u, weight))

    def candidates(u, blocked, distance):
        if u < n:
            return [(distance, u)]
        options = []
        for v, w in graph[u]:
            if v != blocked:
                options.extend(candidates(v, u, distance + w))
        return options

    bags = [set([u]) if u < n else
            {min(candidates(v, u, w))[1] for v, w in graph[u]}
            for u in range(len(graph))]
    assert all(len(bags[u]) == 3 for u in range(n, len(graph)))

    preorder = [(0, 0)]
    for u, parent in preorder:
        preorder.extend((v, u) for v, _ in graph[u] if v != parent)

    extended = []
    quartets = []
    for u, parent in preorder[1:]:
        if u < n or parent < n:
            extended.append((parent, u))
        else:
            side1 = [min(candidates(v, parent, w))[1]
                     for v, w in graph[parent] if v != u]
            side2 = [min(candidates(v, u, w))[1]
                     for v, w in graph[u] if v != parent]
            quartets.append((side1, side2))
            extended.extend(((parent, len(bags)), (len(bags), u)))
            bag = set(side1 + side2)
            assert bag == bags[parent] | bags[u] and len(bag) == 4
            bags.append(bag)
    return bags, extended, quartets


def components(bags, edges, cuts):
    result = {0: set(bags[0])}
    top = {0: 0}
    for parent, u in edges:
        if (parent, u) in cuts:
            top[u] = u
            result[u] = set()
        else:
            top[u] = top[parent]
        result[top[u]].update(bags[u])
    return result


def exhaustive_optima(bags, edges, n):
    best = [len(bags)] * (n + 1)
    for mask in range(1 << len(edges)):
        cut = {edge for i, edge in enumerate(edges) if mask >> i & 1}
        disks = components(bags, edges, cut)
        cap = max(map(len, disks.values()))
        for bound in range(cap, n + 1):
            best[bound] = min(best[bound], len(disks))
    return best


def generated_topologies(n):
    topologies = [((0, n, 1), (1, n, 1), (2, n, 1))]
    for k in range(3, n):
        assembled = []
        for edges in topologies:
            for i, (a, b, _) in enumerate(edges):
                v = n + k - 2
                assembled.append(edges[:i] + edges[i + 1:] +
                                 ((a, v, 1), (b, v, 1), (k, v, 1)))
        topologies = assembled
    return topologies


def pair_distances(n, edges):
    graph = [[] for _ in range(2 * n - 2)]
    for u, v, _ in edges:
        graph[u].append(v)
        graph[v].append(u)
    answer = []
    for origin in range(n):
        row = [None] * len(graph)
        row[origin] = 0
        queue = [origin]
        for u in queue:
            for v in graph[u]:
                if row[v] is None:
                    row[v] = row[u] + 1
                    queue.append(v)
        answer.append(row[:n])
    return answer


def displays(distances, quartet):
    (a, b), (c, d) = quartet
    return (distances[a][b] + distances[c][d]
            < min(distances[a][c] + distances[b][d],
                  distances[a][d] + distances[b][c]))


def run_instance(binary, n, edges, cap, bags, extended, quartets, optimum):
    text = f"{2*n-2} {cap}\n" + "".join(f"{u} {v} {w}\n" for u, v, w in edges)
    lines = subprocess.check_output([binary], input=text, text=True).splitlines()
    assert lines[0].split()[0] == "S"
    taxa, count, max_size, total, shared = map(int, lines[0].split()[1:])
    disks = {}
    cuts = set()
    for line in lines[1:]:
        tag, *items = line.split()
        key, *values = map(int, items)
        if tag == "D":
            disks[key] = set(values)
            assert len(disks[key]) == len(values)
        else:
            assert tag == "C" and len(values) == 1
            cuts.add((key, values[0]))
    assert disks == components(bags, extended, cuts)
    assert count == len(disks) == optimum
    assert taxa == n and 4 <= max_size == max(map(len, disks.values())) <= cap
    assert total == sum(map(len, disks.values())) == n + shared
    assert shared == sum(len(bags[u] & bags[v]) for u, v in cuts)
    assert shared <= 3 * (count - 1)
    assert set.union(*disks.values()) == set(range(n))
    assert all(any(set(a + b) <= s for s in disks.values()) for a, b in quartets)


def check(binary):
    rng = random.Random(2004)
    fixtures = 0
    checked_runs = 0
    for n in (4, 5, 6):
        topologies = generated_topologies(n)
        distances = [pair_distances(n, edges) for edges in topologies]
        sample = topologies if n < 6 else rng.sample(topologies, 18)
        for topology in sample:
            for equal in (True, False):
                edges = [(u, v, 0 if equal else rng.randrange(6))
                         for u, v, _ in topology]
                rng.shuffle(edges)
                bags, extended, quartets = lex_short_bags(n, edges)
                assert sum(all(displays(d, q) for q in quartets) for d in distances) == 1
                for leaf in range(n):
                    support = {i for i, bag in enumerate(bags) if leaf in bag}
                    assert sum(u in support and v in support for u, v in extended) == len(support) - 1
                best = exhaustive_optima(bags, extended, n)
                for cap in range(4, n + 1):
                    run_instance(binary, n, edges, cap, bags, extended, quartets, best[cap])
                    checked_runs += 1
                fixtures += 1
    print(f"Checked {checked_runs} optimal covers across {fixtures} weighted guide trees.")
    print("Exhaustive edge cuts, whole-disk membership, overlap identity and quartet uniqueness agree.")


def caterpillar(n, cap):
    print(2 * n - 2, cap)
    print(0, n, 1)
    print(1, n, 1)
    for j in range(n - 3):
        print(n + j, n + j + 1, 1)
    for j in range(1, n - 3):
        print(j + 1, n + j, 1)
    print(n - 2, 2 * n - 3, 1)
    print(n - 1, 2 * n - 3, 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--binary", help="Compiled disks executable")
    group.add_argument("--caterpillar", nargs=2, type=int, metavar=("TAXA", "CAP"))
    args = parser.parse_args()
    if args.binary:
        check(args.binary)
    else:
        n, cap = args.caterpillar
        if n < 4 or cap < 4:
            parser.error("Both TAXA and CAP must be at least four")
        try:
            caterpillar(n, cap)
        except BrokenPipeError:
            sys.exit(1)
