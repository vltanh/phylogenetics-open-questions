"""Independent unrooted topology, label, and edge-kernel enumeration."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from json import dumps, loads
from math import prod
from pathlib import Path
from random import Random
from re import findall

from solver import Characters, GridLikelihood, Parsimony, parsimony_margin, ranked_joins


@lru_cache(maxsize=None)
def topologies(taxa):
    if len(taxa) == 1:
        return (taxa[0],)
    rest = taxa[1:]
    results = []
    for count in range(len(rest)):
        for subset in combinations(rest, count):
            left = (taxa[0], *subset)
            right = tuple(t for t in rest if t not in subset)
            results.extend(product(topologies(left), topologies(right)))
    return tuple(results)


def to_newick(tree):
    if isinstance(tree, int):
        return str(tree)
    return "(" + ",".join(map(to_newick, tree)) + ")"


def rooted_edges(tree, leaf_count):
    next_inner = leaf_count
    edges = []

    def traverse(subtree, parent):
        nonlocal next_inner
        if isinstance(subtree, int):
            edges.append((parent, subtree))
            return
        this = next_inner
        next_inner += 1
        edges.append((parent, this))
        for child in subtree:
            traverse(child, this)

    traverse(tree, 0)
    return edges, next_inner


def bipartitions(edges, leaf_count):
    neighbor = defaultdict(list)
    for a, b in edges:
        neighbor[a].append(b)
        neighbor[b].append(a)
    found = set()
    for a, b in edges:
        seen = {a}
        pending = [b]
        leaves = set()
        while pending:
            node = pending.pop()
            if node in seen:
                continue
            seen.add(node)
            if node < leaf_count:
                leaves.add(node)
            pending.extend(neighbor[node])
        if 1 < len(leaves) < leaf_count - 1:
            side = set(range(leaf_count)) - leaves if 0 in leaves else leaves
            found.add(frozenset(side))
    return found


def parsimony_oracle(chars, tree):
    leaf_count = len(chars.masks)
    edges, node_count = rooted_edges(tree, leaf_count)
    total = 0
    full = tuple(range(chars.size))
    for site, weight in enumerate(chars.weights):
        allowed = [tuple(j for j in full if states[site] & (1 << j)) for states in chars.masks]
        assignments = product(*allowed, *(full for _ in range(node_count - leaf_count)))
        total += weight * min(sum(plan[u] != plan[v] for u, v in edges) for plan in assignments)
    return total


def likelihood_terms(chars, root, tree):
    leaf_count = len(chars.masks)
    edges, node_count = rooted_edges(tree, leaf_count)
    full = tuple(range(chars.size))
    state_terms = []
    for i in range(len(chars.weights)):
        allowed = [tuple(j for j in full if states[i] & (1 << j)) for states in chars.masks]
        plans = product(*allowed, *(full for _ in range(node_count - leaf_count)))
        state_terms.append([(root[p[0]], tuple((p[a], p[b]) for a, b in edges)) for p in plans])
    return state_terms, len(edges)


def eval_assignment(state_terms, weights, assignment):
    total = 1
    for terms, multiplicity in zip(state_terms, weights, strict=True):
        if multiplicity:
            probability = sum(prior * prod(m[a][b] for m, (a, b) in zip(assignment, states, strict=True))
                              for prior, states in terms)
            total *= probability ** multiplicity
    return total


def exact_likelihood(chars, matrices, root, tree):
    state_terms, number_edges = likelihood_terms(chars, root, tree)
    return max(eval_assignment(state_terms, chars.weights, assignment)
               for assignment in product(matrices, repeat=number_edges))


def realized_tree(record):
    assert record.startswith("(0,") and record.endswith(")")
    tokens = tuple(findall(r"[(),:]|[0-9]+", record[3:-1]))

    def decode(i):
        used = []
        if tokens[i] == "(":
            left, left_kernel, end = decode(i + 1)
            assert tokens[end] == ","
            right, right_kernel, end = decode(end + 1)
            assert tokens[end] == ")"
            tree, i = (left, right), end + 1
            used.extend(left_kernel)
            used.extend(right_kernel)
        else:
            tree, i = int(tokens[i]), i + 1
        assert tokens[i] == ":"
        return tree, (int(tokens[i + 1]), *used), i + 2

    tree, kernels, end = decode(0)
    assert end == len(tokens)
    return tree, kernels


def compare_ranked(model, unordered, reference, width, oracle, counters, prune=False):
    leaf_count = len(model.chars.masks)
    known = bipartitions(rooted_edges(reference, leaf_count)[0], leaf_count) if reference else None
    expected = defaultdict(dict)
    for tree in unordered:
        chosen = bipartitions(rooted_edges(tree, leaf_count)[0], leaf_count)
        distance = len(chosen ^ known) if known is not None else 0
        expected[distance][to_newick((0, tree))] = oracle(tree)
        counters["trees_scored"] += 1
    got, stats = ranked_joins(model, width, reference, prune)
    assert set(got) == set(expected)
    for distance, candidates in got.items():
        values = expected[distance]
        target = sorted(values.values(), reverse=model.maximize)[:width]
        assert target == [candidate.value for candidate in candidates]
        assert len({e.topology for e in candidates}) == len(candidates)
        assert all(e.value == values[e.topology] for e in candidates)
        if isinstance(model, GridLikelihood):
            for e in candidates:
                tree, indices = realized_tree(e.realization)
                assert to_newick((0, tree)) == e.topology
                terms, edge_count = likelihood_terms(model.chars, model.root, tree)
                assert len(indices) == edge_count
                assert e.value == eval_assignment(terms, model.chars.weights, [model.matrices[i] for i in indices])
                counters["edge_witness_checks"] += 1
        counters["ranked_distance_bins"] += 1
    return got, stats


def verify_margin(random, counters):
    for _ in range(350):
        size = random.randint(2, 4)
        m = random.randint(0, 6)
        first, second = [[random.randrange(1, 1 << size) for _ in range(m)] for version in range(2)]
        weights = [random.randrange(5) for _ in range(m)]
        assert max(
            sum(w * (int(not bool(a & (1 << s))) - int(not bool(b & (1 << s))))
                for w, a, b, s in zip(weights, first, second, parent, strict=True))
            for parent in product(range(size), repeat=m)
        ) == parsimony_margin(first, second, weights)
        counters["sharp_boundary_checks"] += 1


def cfn(q):
    return ((1 - q, q), (q, 1 - q))


def replay():
    random = Random(199902)
    counters = Counter()
    for i in range(28):
        n = random.randint(3, 7)
        alphabet = "01" if n > 5 else random.choice(("01", "012"))
        site_count = random.randint(1, 4)
        rows = tuple("".join(random.choice(alphabet) for _ in range(site_count)) for tip in range(n))
        if n <= 5 and i % 4 == 0:
            rows = (rows[0][:-1] + "?", *rows[1:])
        chars = Characters.from_rows(rows, alphabet, tuple(random.randint(0, 3) for _ in range(site_count)))
        trees = topologies(tuple(range(1, n)))
        oracle = lru_cache(maxsize=None)(lambda tree: parsimony_oracle(chars, tree))
        reference = random.choice(trees) if i % 5 else None
        compare_ranked(Parsimony(chars), trees, reference, random.randint(1, 5), oracle, counters)
        _, stats = compare_ranked(Parsimony(chars), trees, reference, 1, oracle, counters, prune=True)
        counters["dominance_prunings"] += stats["dominated"]

    for i in range(12):
        n = random.randint(3, 5)
        site_count = random.randint(1, 3)
        rows = tuple("".join(random.choice("01") for _ in range(site_count)) for tip in range(n))
        if i % 3 == 0:
            rows = (rows[0][:-1] + "?", *rows[1:])
        chars = Characters.from_rows(rows, "01", tuple(random.randint(1, 2) for _ in range(site_count)))
        grid = cfn(Fraction(1, 8)), cfn(Fraction(1, 4))
        root = Fraction(1, 2), Fraction(1, 2)
        objective = GridLikelihood(chars, grid, root)
        trees = topologies(tuple(range(1, n)))
        reference = random.choice(trees) if i % 4 else None
        compare_ranked(objective, trees, reference, random.randint(1, 5),
                       lambda tree: exact_likelihood(chars, grid, root, tree), counters)
        counters["edge_assignments"] += len(trees) * 2 ** (2 * n - 3)

    verify_margin(random, counters)

    root = Fraction(1, 2), Fraction(1, 2)
    q1, q2, delta = Fraction(1, 8), Fraction(1, 4), Fraction(1, 4096)
    coarse = (cfn(q1), cfn(q2))
    fine = (*coarse, cfn(q1 + delta), cfn(q2 - delta))
    chars = Characters.from_rows(("01", "00", "10", "11"), "01")
    for tree in topologies((1, 2, 3)):
        c = exact_likelihood(chars, coarse, root, tree)
        f = exact_likelihood(chars, fine, root, tree)
        assert 0 <= f - c <= 5 * sum(chars.weights) * delta
        counters["grid_approximation_checks"] += 1

    raw = loads((Path(__file__).parent / "example.json").read_text())
    chars = Characters.from_rows(raw["rows"], raw["alphabet"], raw["weights"])
    example_mp, info_mp = ranked_joins(Parsimony(chars), 2, raw["reference"])
    example_ml, info_ml = ranked_joins(GridLikelihood(chars, raw["matrices"], raw["root"]), 2, raw["reference"])
    return {**counters, "fixtures": 40,
            "example_mp": {d: [e.value for e in trees] for d, trees in example_mp.items()},
            "example_ml": {d: [str(e.value) for e in trees] for d, trees in example_ml.items()},
            "example_mp_statistics": info_mp, "example_ml_statistics": info_ml}


if __name__ == "__main__":
    print(dumps(replay(), indent=2))
