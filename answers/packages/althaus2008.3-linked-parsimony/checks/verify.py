"""Independent exact tests of topology, scoring and literal subdivision."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import random
from linked_parsimony import (Network, enumerate_networks, tree_emission,
    minplus_product, network_score, transition_cost, literal_score, reconstruct,
    shortest_completion, expand_subdivision_history, reconstruct_subdivisions)

rng = random.Random(200803)
counts = {"transforms": 0, "literal_emissions": 0, "history_optima": 0,
          "topologies": 0, "pruning": 0, "independent_enumerations": 0,
          "completion_entries": 0, "expanded_histories": 0}

# Dense product kernel, independent of the coordinate-transform algorithm.
for r in range(8):
    for trial in range(25):
        old = [Q(rng.randrange(-10, 21), rng.randrange(1, 7)) for _ in range(1 << r)]
        cs = [[[Q(rng.randrange(-3, 8), rng.randrange(1, 4)) for _ in range(2)]
               for _ in range(2)] for _ in range(r)]
        fast, origin, used = minplus_product(old, cs)
        dense = [min((old[s] + transition_cost(s, t, cs), s)
                     for s in range(1 << r)) for t in range(1 << r)]
        assert fast == [z for z, _ in dense]
        assert origin == [s for _, s in dense]
        assert used == r * (1 << r)
        counts["transforms"] += 1


def brute_emission(network, observed, cost, mask, q):
    """Enumerate full literal vertex labels rather than recurse on a tree."""
    parent = network.selected_parents(mask)
    best = None
    domains = [observed.get(v, range(q)) for v in range(network.size)]
    for assignment in product(*domains):
        value = sum((Q(cost(p, v, assignment[p], assignment[v]))
                     for v, p in enumerate(parent[1:], 1)), Q(0))
        if best is None or value < best:
            best = value
    return best


# Literal adjacency subsets provide an independent tiny topology enumerator.
def adjacency_enumerator(n, r):
    m = 2 * n + 2 * r - 1
    leaves = tuple(range(m - n, m))
    possible = [(u, v) for u in range(m - n) for v in range(u + 1, m)]
    required_edges = 2 * n + 3 * r - 2
    result = set()
    for edges in combinations(possible, required_edges):
        parents = tuple(tuple(u for u, w in edges if w == v) for v in range(m))
        g = Network(parents, leaves)
        try:
            g.validate()
        except AssertionError:
            continue
        result.add(g)
    return result


for n, r in [(2, 0), (3, 0), (4, 0), (2, 1)]:
    expected = adjacency_enumerator(n, r)
    actual = set(enumerate_networks(n, r))
    assert actual == expected
    counts["independent_enumerations"] += 1

graphs = []
for n, r in [(2, 0), (3, 0), (4, 0), (2, 1), (3, 1), (2, 2)]:
    batch = list(enumerate_networks(n, r))
    assert len(batch) == len(set(batch))
    counts["topologies"] += len(batch)
    graphs.extend(batch)

for network in graphs:
    q, length = 2, 3
    n, r = len(network.leaves), len(network.reticulations)
    columns = [[frozenset({rng.randrange(q)}) for _ in range(n)] for _ in range(length)]
    if rng.randrange(3) == 0:
        columns[0][0] = frozenset(range(q))  # genuine missing data
    edge_costs = [{(u, v, a, b): Q(rng.randrange(7), 3)
                   for v in range(1, network.size) for u in network.parents[v]
                   for a in range(q) for b in range(q)} for _ in range(length)]
    callbacks = [(lambda u, v, a, b, table=c: table[u, v, a, b]) for c in edge_costs]
    transitions = [[[[Q(rng.randrange(6), 4) for _ in range(2)] for _ in range(2)]
                    for _ in range(r)] for _ in range(length - 1)]
    result = network_score(network, columns, callbacks, transitions, q)
    literal = []
    for j in range(length):
        observed = {v: columns[j][t] for t, v in enumerate(network.leaves)}
        literal.append([])
        for s in range(1 << r):
            target = brute_emission(network, observed, callbacks[j], s, q)
            assert result["emissions"][j][s] == target
            literal[-1].append(target)
            counts["literal_emissions"] += 1
    all_scores = []
    for history in product(range(1 << r), repeat=length):
        value = sum((literal[j][s] for j, s in enumerate(history)), Q(0))
        value += sum((transition_cost(history[j], history[j + 1], transitions[j])
                      for j in range(length - 1)), Q(0))
        all_scores.append(value)
    assert min(all_scores) == result["score"]
    assert literal_score(network, result["history"], result["assignments"],
                         callbacks, transitions) == result["score"]
    assert result["lower_bound"] <= result["score"]
    assert result["transition_outputs"] == (length - 1) * r * (1 << r)
    for j, states in enumerate(result["assignments"]):
        assert all(states[v] in columns[j][t] for t, v in enumerate(network.leaves))
    counts["history_optima"] += 1
    cut = network_score(network, columns, callbacks, transitions, q,
                        result["lower_bound"] - 1)
    assert cut["pruned"] and result["lower_bound"] - 1 < min(all_scores)
    keep = network_score(network, columns, callbacks, transitions, q, result["score"])
    assert not keep["pruned"] and keep["score"] == result["score"]
    counts["pruning"] += 2

# End-to-end search agrees with unpruned, independently scored topology search.
columns = [[{0}, {0}, {1}], [{0}, {1}, {1}], [{1}, {1}, {0}], [{0}, {1}, {1}]]
matrix = [[0, 3], [1, 0]]
answer = reconstruct(3, 1, columns, matrix, Q(1, 2))
independent = []
for g in enumerate_networks(3, 1):
    emissions = []
    for col in columns:
        observed = {v: col[t] for t, v in enumerate(g.leaves)}
        emissions.append([brute_emission(g, observed,
                         lambda u, v, a, b: matrix[a][b], s, 2) for s in (0, 1)])
    independent.extend(sum(emissions[j][s] for j, s in enumerate(h)) +
                       Q(1, 2) * sum(h[j] != h[j + 1] for j in range(len(h) - 1))
                       for h in product((0, 1), repeat=len(columns)))
assert answer["score"] == min(independent)

bad = [[0, 3, 1], [3, 0, 1], [1, 1, 0]]
assert bad[0][1] == 3 > bad[0][2] + bad[2][1] == 2

# Exhaustive simple paths independently verify every completion entry.
for q in range(1, 6):
    for trial in range(20):
        matrix = [[Q(0) if a == b else Q(rng.randrange(8), 3)
                   for b in range(q)] for a in range(q)]
        completed, paths = shortest_completion(matrix)
        for a in range(q):
            for b in range(q):
                candidates = [Q(0)] if a == b else []
                other = [x for x in range(q) if x not in (a, b)]
                if a != b:
                    for k in range(len(other) + 1):
                        for middle in permutations(other, k):
                            p = (a,) + middle + (b,)
                            candidates.append(sum((matrix[x][y] for x, y in zip(p, p[1:])), Q(0)))
                assert completed[a][b] == min(candidates)
                counts["completion_entries"] += 1
        if q <= 4:
            for g in graphs[::7]:
                columns = [[{rng.randrange(q)} for _ in g.leaves] for _ in range(3)]
                r = len(g.reticulations)
                trans = [[((0, Q(1, 3)), (Q(1, 3), 0))] * r for _ in range(2)]
                costs = [lambda u, v, a, b: completed[a][b] for _ in columns]
                optimum = network_score(g, columns, costs, trans, q)
                expanded = expand_subdivision_history(g, optimum["history"],
                    optimum["assignments"], matrix, trans)
                assert expanded["direct_score"] == optimum["score"]
                assert expanded["vertices"] == g.size + max(0, q - 2) * sum(map(len, g.parents))
                counts["expanded_histories"] += 1

# A global example has a strict benefit from actually switching parents.
hybrid_data = [[{0}, {0}, {1}, {1}], [{0}, {1}, {0}, {1}]]
hybrid = reconstruct(4, 1, hybrid_data, [[0, 1], [1, 0]], Q(1, 4))
assert hybrid["score"] == Q(9, 4) and hybrid["history"] == (1, 0)
assert hybrid["topologies"] == 462
# Each variable binary column costs at least one; a switch costs 1/4.
# With no switch the two incompatible quartet patterns cost at least three.
assert reconstruct(4, 0, hybrid_data, [[0, 1], [1, 0]], Q(1, 4))["score"] == 3

# Literal chains with common lengths across sites and nonzero diagonal costs.
from math import lcm
from shared_lengths import chain_bound, length_choices, solve_lengths, subdivide

for q in range(1, 6):
    matrices = [[[int(b != (a+1) % d) for b in range(q)] for a in range(q)]
                for d in range(1, q+1)]
    period = lcm(*range(1, q+1))
    assert period <= chain_bound(q)
    assert period in length_choices(matrices)

flip = [[1, 0], [0, 1]]
sites = [[{0}, {0}], [{0}, {1}]]
assert solve_lengths(2, 0, sites, [flip, flip])["score"] == 1
assert sum(solve_lengths(2, 0, [col], [flip])["score"] for col in sites) == 0
assert solve_lengths(2, 0, [[{0}, {1}]], [flip])["score"] == 0
assert reconstruct(2, 0, [[{0}, {1}]], flip)["score"] == 1

skeleton = next(enumerate_networks(2, 1))
retic, = skeleton.reticulations
lengths = {(u, v): (3 if v == retic else 1)
           for v, ps in enumerate(skeleton.parents) for u in ps}
expanded, chains = subdivide(skeleton, lengths)
for mask in (0, 1):
    cost = lambda u, v, a, b: Q(1)
    observed = dict(zip(expanded.leaves, sites[mask], strict=True))
    assert tree_emission(expanded, observed, cost, mask, 2)[0] == expanded.size-1
    assert brute_emission(expanded, observed, cost, mask, 2) == expanded.size-1
    inactive = skeleton.parents[retic][1-mask]
    path = chains[inactive, retic]
    par = expanded.selected_parents(mask)
    assert par[path[-1]] != path[-2] and all(par[y] == x for x, y in zip(path, path[1:-1]))

# Enumerate literal endpoint and interior labellings independently of dominance pruning.
for _ in range(24):
    matrices = [[[rng.randrange(4) for _ in range(2)] for _ in range(2)] for _ in sites]
    costs = [lambda u, v, a, b, mat=mat: mat[a][b] for mat in matrices]
    best = None
    for left, right in product(range(1, chain_bound(2)+2), repeat=2):
        graph, _ = subdivide(next(enumerate_networks(2, 0)), {(0, 1): left, (0, 2): right})
        value = sum(brute_emission(graph, dict(zip(graph.leaves, col, strict=True)),
                                   cb, 0, 2) for col, cb in zip(sites, costs, strict=True))
        if best is None or value < best:
            best = value
    assert solve_lengths(2, 0, sites, matrices)["score"] == best
paid = solve_lengths(2, 1, sites, [flip, flip], Q(1, 2))
assert paid["score"] == Q(1, 2) and paid["history"][0] != paid["history"][1]
assert all(row[mask] == 0 for row, mask in zip(paid["emissions"], paid["history"], strict=True))
assert solve_lengths(2, 1, sites, [flip, flip], Q(0))["score"] == 0
print("Shared-length cutoffs, literal expansions and inactive prefixes agree")

print(counts)
print("global_example", {k: answer[k] for k in
      ("score", "history", "topologies", "pruned_topologies")})
print("switching_example", {k: hybrid[k] for k in
      ("score", "history", "topologies", "pruned_topologies")})
