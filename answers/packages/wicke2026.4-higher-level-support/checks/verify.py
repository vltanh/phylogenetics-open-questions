"""Independent enumeration of roots, assignments and small mixed graphs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import prod
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from blob_support import Template, event_weights, profile_weights


def away_from(tree, start):
    parent = {start: None}
    visit = [start]
    for v in visit:
        for u in tree[v]:
            if u != parent[v]:
                parent[u] = v
                visit.append(u)
    return parent


def brute_scaffold(tree, library, stats):
    all_vertices = tuple(tree)
    offsets = {v: j for j, v in enumerate(all_vertices)}
    vertex_parents = [away_from(tree, v) for v in all_vertices]
    edges = [(v, u) for v in all_vertices for u in tree[v] if offsets[v] < offsets[u]]
    edge_parents = [away_from(tree, v) for v, _ in edges]
    total = F(0)
    feasible = []
    results = {v: [F(0)] * len(library[v]) for v in tree}
    for choices in product(*(range(len(library[v])) for v in all_vertices)):
        assignment = {v: library[v][choice] for v, choice in zip(all_vertices, choices)}
        num_roots = 0
        for v, parent in zip(all_vertices, vertex_parents):
            num_roots += assignment[v][1] and all(parent[u] in assignment[u][0] for u in tree if u != v)
        for (v, w), parent in zip(edges, edge_parents):
            num_roots += (w in assignment[v][0] and v in assignment[w][0] and
                          all(parent[u] in assignment[u][0] for u in tree if u not in (v, w)))
        stats["assignments_enumerated"] += 1
        stats["multiple_root_assignments"] += num_roots > 1
        if num_roots:
            feasible.append(choices)
            weight = prod(F(assignment[v][2]) for v in tree)
            total += weight
            for v, choice in zip(all_vertices, choices):
                results[v][choice] += weight
    return (total, {v: tuple(weights) for v, weights in results.items()}), feasible


def check_majority_filters(tree, library, feasible, rng, stats):
    if not feasible:
        return
    chosen = [rng.choice(feasible) for _ in range(7)]
    for _ in range(6):
        allowed = {}
        for index, v in enumerate(tree):
            proposed = {j for j in range(len(library[v])) if rng.random() < 0.7}
            if sum(choice[index] in proposed for choice in chosen) * 2 <= len(chosen):
                proposed = set(range(len(library[v])))
            allowed[v] = proposed
        assert any(all(choice[i] in allowed[v] for i, v in enumerate(tree)) for choice in feasible)
        stats["majority_filter_cases"] += 1


def theta(ports):
    entry_a, entry_b, nested_exit, direct_exit = ports
    return Template(
        dict(zip((entry_a, entry_b, nested_exit, direct_exit), ("a", "d", "f", "j"))),
        (("a", "b"), ("b", "d"), ("h", "f")),
        (("a", "h"), ("b", "h"), ("f", "j"), ("d", "j")),
    )


def glued(tree, chosen):
    undirected = []
    directed = []
    vertices = {}
    for v, template in chosen.items():
        vertices[v] = lambda attach, v=v: (v, attach)
        undirected.extend((vertices[v](a), vertices[v](b)) for a, b in template.undirected)
        directed.extend((vertices[v](a), vertices[v](b)) for a, b in template.directed)
    for v, u in combinations(tree, 2):
        if u in tree[v]:
            undirected.append((vertices[v](chosen[v].ports[u]), vertices[u](chosen[u].ports[v])))
    leaves = {(v, "tip"): v for v in tree if len(tree[v]) == 1}
    return undirected, directed, leaves


def brute_directions(undirected, directed, leaves):
    vertices = {v for a in undirected + directed for v in a}
    hybrids = {b for _, b in directed}
    root = object()
    for edge_index, (a, b) in enumerate(undirected):
        fixed = directed + [(root, a), (root, b)]
        free = undirected[:edge_index] + undirected[edge_index + 1:]
        for choices in product((False, True), repeat=len(free)):
            arcs = fixed + [(m, n) if swap else (n, m) for (m, n), swap in zip(free, choices)]
            incoming = Counter(b for _, b in arcs)
            if any(incoming[v] != (2 if v in hybrids else 1) for v in vertices):
                continue
            children = {v: [] for v in vertices | {root}}
            for a, b in arcs:
                children[a].append(b)
            queue = [root]
            for v in queue:
                for u in children[v]:
                    incoming[u] -= 1
                    if incoming[u] == 0:
                        queue.append(u)
            if len(queue) != len(vertices) + 1:
                continue
            assert all(len(children[v]) == (0 if v in leaves else 1 if v in hybrids else 2)
                       for v in vertices)
            signatures = {}
            for h in hybrids:
                reached = {h}
                queue = [h]
                for v in queue:
                    for u in children[v]:
                        if u not in reached:
                            reached.add(u)
                            queue.append(u)
                signatures[h] = frozenset(leaves[v] for v in reached & leaves.keys())
            yield edge_index, signatures


def check_level_two(stats):
    tree = {0: (1, 2, 3, 4), 1: (0, 5, 6, 7)}
    tree.update({p: (0,) for p in (2, 3, 4)})
    tree.update({p: (1,) for p in (5, 6, 7)})
    candidate = {0: [theta((2, 3, 1, 4)), theta((1, 2, 3, 4)), theta((1, 3, 2, 4))],
                 1: [theta((5, 6, 0, 7)), theta((0, 5, 6, 7)), theta((0, 6, 5, 7))]}
    candidate.update({p: [Template({ns[0]: "tip"}, (), ())] for p, ns in tree.items() if p >= 2})
    info = {v: [g.analyze() for g in options] for v, options in candidate.items()}
    profile = {(0, 1): 2, (0, 2): 2, (1, 0): 2, (2, 0): 2, (1, 1): 1, (2, 2): 1}
    raw = [[sum(w for ids, w in profile.items() if ids[v] == j)
            for j in range(3)] for v in (0, 1)]
    assert raw == [[4, 3, 3], [4, 3, 3]]
    library = {v: [(a, i, raw[v][j] if v in (0, 1) else 1) for j, (a, i, _) in enumerate(data)]
               for v, data in info.items()}
    for v in (0, 1):
        g = candidate[v][0]
        core = g.undirected + g.directed
        vertices = set(g.ports.values()) | {u for e in core for u in e}
        assert len(core) - len(vertices) + 1 == 2
        for edge in core:
            after = {u: [] for u in vertices}
            for a, b in core:
                if (a, b) != edge:
                    after[a].append(b)
                    after[b].append(a)
            reached = {next(iter(vertices))}
            queue = list(reached)
            for u in queue:
                for v in after[u]:
                    if v not in reached:
                        reached.add(v)
                        queue.append(v)
            assert reached == vertices
    z, weights = profile_weights(tree, library, 0)
    assert z == 84 and weights[0] == weights[1] == (24, 30, 30)
    assert event_weights(weights[0], [g[2] for g in info[0]], lambda c: c[frozenset({1, 4})]) / z == F(2, 7)
    half_profile = {(0, 1): 1, (1, 0): 1}
    assert all(F(sum(w for ids, w in half_profile.items() if ids[v] == 0), 2) == F(1, 2)
               for v in (0, 1))
    stats["sharp_majority_counterexamples"] = 1
    for i, j in product(range(3), repeat=2):
        choices = {v: options[i if v == 0 else j if v == 1 else 0] for v, options in candidate.items()}
        undirected, directed, leaves = glued(tree, choices)
        roots = list(brute_directions(undirected, directed, leaves))
        assert bool(roots) == bool(i or j)
        assert (i, j) not in profile or roots
        stats["expanded_level_two_assignments"] += 1
        for _, signed in roots:
            stats["expanded_root_orientations"] += 1
            counters = {0: Counter(), 1: Counter()}
            for (b, _), clade in signed.items():
                counters[b][clade] += 1
            for b, idx in enumerate((i, j)):
                blocks = {u: frozenset(p for p in away_from(tree, b)
                                       if p in leaves.values() and
                                       first_step(tree, b, p) == u) for u in tree[b]}
                predicted = Counter()
                for signature, multiplicity in info[b][idx][2].items():
                    predicted[frozenset().union(*(blocks[u] for u in signature))] += multiplicity
                assert counters[b] == predicted
                stats["expanded_hybrid_signature_comparisons"] += 1


def first_step(tree, start, target):
    parent = away_from(tree, start)
    while target != start and parent[target] != start:
        target = parent[target]
    return target


def check_boundaries():
    # A retained two-port blob has a free entry at y and a nested hybrid exit at x.
    two_port = Template(
        {"entry": "y", "exit": "x"},
        (("y", "b"),),
        (("y", "a"), ("b", "a"), ("a", "x"), ("b", "x")),
    )
    assert two_port.analyze() == (frozenset({"entry"}), True, Counter({frozenset({"exit"}): 2}))
    tree = {None: ("middle",), "middle": (None, "exit"), "exit": ("middle",)}
    selected = {
        None: Template({"middle": "tip"}, (), ()),
        "middle": Template({None: "y", "exit": "x"}, two_port.undirected, two_port.directed),
        "exit": Template({"middle": "tip"}, (), ()),
    }
    library = {}
    for v, template in selected.items():
        allowed, internal, _ = template.analyze()
        library[v] = [(allowed, internal, 1)]
    roots = list(brute_directions(*glued(tree, selected)))
    assert len(roots) == 2
    assert all(Counter(signatures.values()) == Counter({frozenset({"exit"}): 2})
               for _, signatures in roots)
    assert profile_weights({v: iter(neighbors) for v, neighbors in tree.items()}, library, None) == (
        1, {v: (1,) for v in tree})
    empty_library = {**library, "middle": []}
    assert profile_weights(tree, empty_library, None) == (0, {None: (0,), "middle": (), "exit": (0,)})
    for bad_tree in ({0: [1], 1: []}, {0: [1, 1], 1: [0]}, {0: [0]}):
        try:
            profile_weights(bad_tree, {}, 0)
        except ValueError:
            pass
        else:
            raise AssertionError("a malformed scaffold was accepted")
    try:
        event_weights((1,), (), bool)
    except ValueError:
        pass
    else:
        raise AssertionError("an unmatched event row was silently dropped")


def main():
    check_boundaries()
    stats = Counter()
    rng = random.Random(82914)
    for n in range(1, 9):
        for _ in range(24):
            tree = {v: [] for v in range(n)}
            for v in range(1, n):
                parent = rng.randrange(v)
                tree[parent].append(v)
                tree[v].append(parent)
            library = {}
            for v in tree:
                options = []
                for _ in range(rng.randint(1, 3)):
                    allowed = frozenset(u for u in tree[v] if rng.random() < 0.5)
                    inside = not allowed or rng.random() < 0.5
                    options.append((allowed, inside, F(rng.randrange(5), rng.randint(1, 4))))
                library[v] = options
            expected, feasible = brute_scaffold(tree, library, stats)
            for ref in tree:
                z, weights = profile_weights(tree, library, ref)
                assert (z, weights) == expected
                assert all(sum(row) == z for row in weights.values())
                stats["rerooted_profiles"] += 1
            stats["profiles"] += 1
            check_majority_filters(tree, library, feasible, random.Random(511 + stats["profiles"]), stats)
    check_level_two(stats)
    print(json.dumps(dict(stats), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
