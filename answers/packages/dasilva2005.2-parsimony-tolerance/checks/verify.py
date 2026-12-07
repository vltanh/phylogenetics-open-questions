"""Independent Sankoff, history and unrooted topology checks."""

from fractions import Fraction as Q
from itertools import combinations
from math import prod
import json
from pathlib import Path
from random import Random
import subprocess
import sys

from parsimony import Forests, read_data, perfect_count, run_search


def states(site):
    return [1 << i for i in range(max(site).bit_length()) if any(mask & (1 << i) for mask in site)]


def oracle_star(forest, data):
    score = Q(0)
    for site, w in zip(data.patterns, data.weights):
        alphabet = states(site)

        def cond(tree):
            if isinstance(tree, int):
                penalty = 4 * len(site)
                return tuple(0 if site[tree] & s else penalty for s in alphabet)
            children = tuple(cond(q) for q in tree)
            return tuple(sum(min(value + (a != b) for b, value in zip(alphabet, child))
                             for child in children) for a in alphabet)

        score += w * min(cond(forest))
    return score


def replace_pair(items, i, j, replacement):
    return tuple(el for k, el in enumerate(items) if k not in (i, j)) + (replacement,)


def spells(f, tree):
    return tree if f.arms[tree].children is None else tuple(spells(f, t) for t in f.arms[tree].children)


def join_checks():
    rng = Random(416)
    checks = 0
    for _ in range(180):
        n, sites = rng.randint(4, 8), rng.randint(0, 8)
        chars = []
        for _ in range(sites):
            alphabet = range(rng.randint(2, 5))
            chars.append({"states": [rng.sample(alphabet, rng.randint(1, len(alphabet))) for _ in range(n)],
                          "weight": str(Q(rng.randrange(9), rng.randint(1, 9)))})
        data = read_data({"taxa": [str(i) for i in range(n)], "characters": chars})
        arena = Forests(data)
        forest = tuple(range(n))
        while len(forest) > 3:
            score, mode = arena.star(forest)
            expanded = tuple(spells(arena, t) for t in forest)
            assert score == oracle_star(expanded, data)
            for i, j in combinations(range(len(forest)), 2):
                child = replace_pair(expanded, i, j, (expanded[i], expanded[j]))
                predicted = score - arena.gain(forest[i], forest[j], mode)
                assert predicted == oracle_star(child, data)
                checks += 1
            i, j = sorted(rng.sample(range(len(forest)), 2))
            forest = replace_pair(forest, i, j, arena.join(forest[i], forest[j]))
    return checks


def tree_members(tree):
    return 1 << tree if isinstance(tree, int) else tree_members(tree[0]) | tree_members(tree[1])


def history_split(forest, n):
    universe = (1 << n) - 1
    edges = set()

    def scan(tree):
        if not isinstance(tree, int):
            clade = tree_members(tree)
            complement = universe ^ clade
            if min(clade.bit_count(), complement.bit_count()) > 1:
                edges.add(min(clade, complement))
            for child in tree:
                scan(child)

    for tree in forest:
        scan(tree)
    return tuple(sorted(edges))


def direct_history(data, relative, threshold):
    recorded = {}
    n = len(data.taxa)

    def traverse(forest, bound):
        if len(forest) == 3:
            code = history_split(forest, n)
            current = recorded.get(code)
            if current is None or bound < current[0]:
                recorded[code] = (bound, oracle_star(forest, data))
            return
        alternatives = [replace_pair(forest, i, j, (forest[i], forest[j]))
                        for i, j in combinations(range(len(forest)), 2)]
        choices = [(tree, oracle_star(tree, data)) for tree in alternatives]
        best = min(score for _, score in choices)
        for child, score in choices:
            gap = score - best
            if relative and gap and not best:
                continue
            needed = gap / best if relative and best else gap
            candidate = max(bound, needed)
            if threshold is None or candidate <= threshold:
                traverse(child, candidate)

    traverse(tuple(range(n)), Q(0))
    return recorded


def search_checks():
    rng = Random(90)
    count = 0
    for _ in range(24):
        n = rng.randint(4, 6)
        chars = [{"states": [rng.choice([0, 1, 2, [0, 1]]) for _ in range(n)],
                  "weight": str(Q(rng.randrange(1, 6), rng.randrange(1, 4)))}
                 for _ in range(rng.randint(1, 6))]
        data = read_data({"taxa": [str(i) for i in range(n)], "characters": chars})
        for rel in (False, True):
            for cutoff in (Q(0), Q(1, 5), None):
                _, terminal, records, _ = run_search(data, cutoff, rel)
                fast = {key: (records[t].threshold, records[t].score) for key, t in terminal.items()}
                assert fast == direct_history(data, rel, cutoff)
                count += 1
    return count


def unrooted_trees(n):
    graphs = [{-1: {0, 1, 2}, 0: {-1}, 1: {-1}, 2: {-1}}]
    for leaf in range(3, n):
        expanded = []
        for graph in graphs:
            for a, b in ((u, v) for u in graph for v in graph[u] if u < v):
                child = {k: v.copy() for k, v in graph.items()}
                inside = -leaf
                child[a].remove(b)
                child[b].remove(a)
                child[a].add(inside)
                child[b].add(inside)
                child[inside] = {a, b, leaf}
                child[leaf] = {inside}
                expanded.append(child)
        graphs = expanded
    return graphs


def graph_splits(graph, n):
    universe = (1 << n) - 1
    inside = set(k for k in graph if k < 0)

    def side(start, blocked):
        visit = [start]
        seen = {blocked, start}
        mask = 0
        while visit:
            node = visit.pop()
            if node >= 0:
                mask |= 1 << node
            for neighbor in graph[node] - seen:
                visit.append(neighbor)
                seen.add(neighbor)
        return mask

    return tuple(sorted(min(mask, universe ^ mask) for a in inside for b in graph[a] & inside if a < b
                        for mask in (side(a, b),)))


def perfect_checks():
    rng = Random(295)
    count = 0
    for n in range(4, 8):
        universe = [graph_splits(g, n) for g in unrooted_trees(n)]
        assert len(universe) == len(set(universe))
        for _ in range(24):
            base = rng.choice(universe)
            mandatory = [mask for mask in base if rng.choice((True, False))]
            raw = {"taxa": [str(i) for i in range(n)], "characters": [
                {"states": [int(bool(mask & (1 << i))) for i in range(n)],
                 "weight": str(Q(rng.randint(1, 7), rng.randint(1, 5)))}
                for mask in mandatory + [1, 0]
            ]}
            data = read_data(raw)
            _, result, _, _ = run_search(data, Q(0))
            expected = {tree for tree in universe if set(mandatory) <= set(tree)}
            assert set(result) == expected
            score = sum((Q(c["weight"]) for c in raw["characters"] if len(set(c["states"])) == 2), Q(0))
            assert perfect_count(data) == (score, len(expected))
            count += 1
    return count


def witness():
    here = Path(__file__).parent
    data = read_data(json.loads((here / "example.json").read_text()))
    assert perfect_count(data) is None
    for relative, first in ((False, Q(1)), (True, Q(1, 11))):
        panel, zero, records, _ = run_search(data, Q(0), relative)
        assert {records[t].score for t in zero.values()} == {11}
        panel, complete, records, _ = run_search(data, None, relative)
        assert len(complete) == 15
        best = {key: records[t] for key, t in complete.items() if records[t].score == 10}
        assert set(best) == {(3, 12)} and best[(3, 12)].threshold == first
        _, reached, _, _ = run_search(data, first, relative)
        assert set(best) <= set(reached)
    result = subprocess.run([sys.executable, str(here / "parsimony.py"), str(here / "example.json"),
                             "--relative", "--tolerance", "1/11"],
                            check=True, capture_output=True, text=True)
    assert 10 == min(int(t["score"]) for t in json.loads(result.stdout)["topologies"])


def input_and_zero_score_checks():
    names = ["A", "B", "C", "D", "E"]
    for raw in (
        {"taxa": "ABCDE", "characters": []},
        {"taxa": names, "characters": ""},
        {"taxa": names, "characters": [{"states": "00110"}]},
    ):
        try:
            read_data(raw)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted malformed input: {raw}")
    # Every leaf admits the common state 0, including the ambiguous observations.
    data = read_data({"taxa": names, "characters": [
        {"states": [[0, 1], 0, [0, 2], [0, 1], 0], "weight": "2/7"}
    ]})
    _, terminals, histories, _ = run_search(data, Q(0), relative=True)
    assert set(terminals) == {graph_splits(g, len(names)) for g in unrooted_trees(len(names))}
    assert {(histories[t].score, histories[t].threshold) for t in terminals.values()} == {(0, 0)}


if __name__ == "__main__":
    print(f"Checked {join_checks()} exact modal gains against Sankoff")
    print(f"Checked {search_checks()} threshold panels against exhaustive ordered histories")
    print(f"Checked {perfect_checks()} compatible binary panels against independent unrooted topology enumeration")
    large_star = read_data({"taxa": [str(i) for i in range(24)], "characters": []})
    assert perfect_count(large_star) == (0, prod(range(1, 44, 2)))
    input_and_zero_score_checks()
    witness()
    print("Verified the five-taxon optimum enters at absolute tolerance 1 or relative tolerance 1/11")
