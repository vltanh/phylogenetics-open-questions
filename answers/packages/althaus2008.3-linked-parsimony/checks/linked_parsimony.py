"""Exact site-linked parsimony on literal ordered, binary network DAGs.

All costs are Fraction-compatible. No graph suppression or rerooting occurs.
This reference implementation uses no external libraries.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product


@dataclass(frozen=True)
class Network:
    parents: tuple
    leaves: tuple  # leaf index for taxon 0, 1, ...

    @property
    def size(self):
        return len(self.parents)

    @property
    def reticulations(self):
        return tuple(v for v, ps in enumerate(self.parents) if len(ps) == 2)

    def validate(self):
        return self._validate(allow_unary=False)

    def _validate(self, allow_unary):
        assert self.size >= 3 and self.parents[0] == ()
        out = [0] * self.size
        for v, ps in enumerate(self.parents[1:], 1):
            assert len(ps) in (1, 2) and len(set(ps)) == len(ps)
            assert all(0 <= p < v for p in ps)
            for p in ps:
                out[p] += 1
        assert out[0] == 2
        assert set(self.leaves) == {v for v, d in enumerate(out) if d == 0}
        assert len(self.leaves) == len(set(self.leaves))
        unary = 0
        for v in range(1, self.size):
            degree = len(self.parents[v]), out[v]
            if allow_unary and degree == (1, 1):
                unary += 1
            else:
                assert degree in ((1, 0), (1, 2), (2, 1))
        assert self.size == 2 * len(self.leaves) + 2 * len(self.reticulations) - 1 + unary
        return True

    def selected_parents(self, mask):
        index = {v: j for j, v in enumerate(self.reticulations)}
        return (None,) + tuple(
            ps[(mask >> index[v]) & 1] if len(ps) == 2 else ps[0]
            for v, ps in enumerate(self.parents[1:], 1)
        )


def tree_emission(network, observed, cost, mask, q):
    """Return the exact Sankoff score and a full vertex-state witness.

    observed maps actual leaf vertices to allowed nonempty state sets.
    cost(parent_vertex, child_vertex, parent_state, child_state) is directed.
    Unobserved dead sinks of a switching remain present and have zero local cost.
    """
    parents = network.selected_parents(mask)
    children = [[] for _ in parents]
    for v, p in enumerate(parents[1:], 1):
        children[p].append(v)
    dp = [[None] * q for _ in parents]
    choice = {}
    for v in reversed(range(network.size)):
        for a in range(q):
            if v in observed and a not in observed[v]:
                continue
            total = Q(0)
            for w in children[v]:
                candidates = [(Q(cost(v, w, a, b)) + dp[w][b], b)
                              for b in range(q) if dp[w][b] is not None]
                if not candidates:
                    total = None
                    break
                value, b = min(candidates)
                total += value
                choice[v, a, w] = b
            dp[v][a] = total
    value, root_state = min((z, a) for a, z in enumerate(dp[0]) if z is not None)
    states = [None] * network.size
    states[0] = root_state
    for v in range(network.size):
        for w in children[v]:
            states[w] = choice[v, states[v], w]
    assert all(a is not None for a in states)
    return value, tuple(states)


def minplus_product(values, matrices):
    """Dense product-kernel minimum in r*2**r coordinate outputs.

    Returns values, an attaining old-state index for each new state, and the
    number of coordinate outputs evaluated. Each output uses two additions
    and one comparison. Both outputs in a pair read the pre-update pair.
    """
    k = len(values)
    assert k == 1 << len(matrices)
    values = list(map(Q, values))
    origins = list(range(k))
    work = 0
    for j, c in enumerate(matrices):
        bit = 1 << j
        for low in range(k):
            if low & bit:
                continue
            high = low | bit
            old0, old1 = values[low], values[high]
            org0, org1 = origins[low], origins[high]
            values[low], origins[low] = min(
                (old0 + Q(c[0][0]), org0), (old1 + Q(c[1][0]), org1))
            values[high], origins[high] = min(
                (old0 + Q(c[0][1]), org0), (old1 + Q(c[1][1]), org1))
            work += 2
    return values, origins, work


def transition_cost(old, new, matrices):
    return sum((Q(c[(old >> j) & 1][(new >> j) & 1])
                for j, c in enumerate(matrices)), Q(0))


def network_score(network, columns, costs, transitions, q, incumbent=None):
    """Joint optimum over vertex sequences and switching histories.

    columns[j][taxon] is a nonempty allowed-state set. costs[j] is an
    edge-specific callback. transitions[j-1][retic][old_bit][new_bit] is
    the switching cost from column j-1 to column j. Nonnegative transitions
    permit independent-column lower-bound pruning against incumbent.
    """
    network.validate()
    assert q >= 1 and len(columns) == len(costs) and columns
    assert len(transitions) == len(columns) - 1
    r = len(network.reticulations)
    assert all(len(cs) == r for cs in transitions)
    emissions, witnesses = [], []
    for col, c in zip(columns, costs):
        assert len(col) == len(network.leaves)
        observed = {v: frozenset(col[t]) for t, v in enumerate(network.leaves)}
        assert all(states and states.issubset(range(q)) for states in observed.values())
        pairs = [tree_emission(network, observed, c, s, q) for s in range(1 << r)]
        emissions.append([a for a, _ in pairs])
        witnesses.append([a for _, a in pairs])
    lower = sum(map(min, emissions), Q(0))
    if incumbent is not None:
        assert all(Q(x) >= 0 for cs in transitions for c in cs for row in c for x in row)
        if Q(incumbent) < lower:
            return {"pruned": True, "lower_bound": lower}
    dp = emissions[0]
    back, operations = [], 0
    for j, cs in enumerate(transitions, 1):
        transformed, old, used = minplus_product(dp, cs)
        dp = [transformed[s] + emissions[j][s] for s in range(1 << r)]
        back.append(old)
        operations += used
    value, state = min((a, s) for s, a in enumerate(dp))
    history = [state]
    for old in reversed(back):
        state = old[state]
        history.append(state)
    history.reverse()
    assignments = tuple(witnesses[j][s] for j, s in enumerate(history))
    return {"pruned": False, "score": value, "history": tuple(history),
            "assignments": assignments, "emissions": tuple(map(tuple, emissions)),
            "lower_bound": lower, "transition_outputs": operations}


def literal_score(network, history, assignments, costs, transitions):
    value = Q(0)
    for j, s in enumerate(history):
        parents = network.selected_parents(s)
        value += sum((Q(costs[j](p, v, assignments[j][p], assignments[j][v]))
                      for v, p in enumerate(parents[1:], 1)), Q(0))
        if j:
            value += transition_cost(history[j - 1], s, transitions[j - 1])
    return value


def enumerate_networks(n, r):
    """Complete finite enumeration of reduced binary topologies.

    No isomorphism deduplication is needed for correctness. Every DAG has a
    topological order with its root first and its labelled leaves last in
    their specified order. All remaining orders are represented here.
    """
    assert n >= 2 and r >= 0
    size = 2 * n + 2 * r - 1
    first_leaf = size - n
    leaves = tuple(range(first_leaf, size))
    for retics in combinations(range(1, first_leaf), r):
        retics = frozenset(retics)
        capacity = [2 if v == 0 or (v < first_leaf and v not in retics)
                    else 1 if v in retics else 0 for v in range(size)]
        parents = [()]

        def extend(v):
            if v == size:
                if not any(capacity):
                    result = Network(tuple(parents), leaves)
                    result.validate()
                    yield result
                return
            degree = 2 if v in retics else 1
            available = [p for p in range(v) if capacity[p]]
            for ps in combinations(available, degree):
                for p in ps:
                    capacity[p] -= 1
                parents.append(ps)
                yield from extend(v + 1)
                parents.pop()
                for p in ps:
                    capacity[p] += 1

        yield from extend(1)


def reconstruct(n, r, columns, matrix, switch_penalty=0):
    """Global optimum over every reduced binary network with exactly r reticulations."""
    q = len(matrix)
    assert all(len(row) == q for row in matrix)
    assert all(Q(a) >= 0 for row in matrix for a in row)
    assert Q(switch_penalty) >= 0
    costs = [lambda u, v, a, b: Q(matrix[a][b]) for _ in columns]
    one = ((Q(0), Q(switch_penalty)), (Q(switch_penalty), Q(0)))
    transitions = [[one] * r for _ in columns[1:]]
    best, count, pruned = None, 0, 0
    for network in enumerate_networks(n, r):
        count += 1
        result = network_score(network, columns, costs, transitions, q,
                               None if best is None else best[1]["score"])
        if result["pruned"]:
            pruned += 1
        elif best is None or result["score"] < best[1]["score"]:
            best = network, result
    if best is None:
        raise ValueError("No network satisfies the specified n,r constraints")
    return {"network": best[0], **best[1], "topologies": count, "pruned_topologies": pruned}


def shortest_completion(matrix):
    """Directed shortest-path completion, with simple attaining state paths."""
    q = len(matrix)
    assert q and all(len(row) == q for row in matrix)
    d = [list(map(Q, row)) for row in matrix]
    assert all(x >= 0 for row in d for x in row)
    assert all(d[a][a] == 0 for a in range(q))
    paths = [[[a] if a == b else [a, b] for b in range(q)] for a in range(q)]
    for k in range(q):
        for a in range(q):
            for b in range(q):
                if d[a][k] + d[k][b] < d[a][b]:
                    d[a][b] = d[a][k] + d[k][b]
                    paths[a][b] = paths[a][k][:-1] + paths[k][b]
    for a in range(q):
        for b in range(q):
            p = paths[a][b]
            assert p[0] == a and p[-1] == b and len(p) <= q
            assert len(set(p)) == len(p)
            assert sum((Q(matrix[x][y]) for x, y in zip(p, p[1:])), Q(0)) == d[a][b]
    return d, paths


def expand_subdivision_history(network, history, assignments, matrix, transitions):
    """Realize completed costs using direct costs on a literal subdivided graph.

    Every skeleton arc receives the same number max(1,q-1) of edges. On an
    unselected incoming reticulation arc all added unary states equal its
    source state, so its prefix incurs zero cost. Only its final arc is
    unselected. This distinction is essential for the source model.
    """
    q = len(matrix)
    completed, paths = shortest_completion(matrix)
    length = max(1, q - 1)
    chains, edges, count = {}, [], network.size
    for v, parents in enumerate(network.parents[1:], 1):
        for u in parents:
            internal = tuple(range(count, count + length - 1))
            count += length - 1
            chain = (u,) + internal + (v,)
            chains[u, v] = chain
            edges.extend(zip(chain, chain[1:]))
    expanded, active_by_site = [], []
    value = Q(0)
    for j, (mask, labels) in enumerate(zip(history, assignments)):
        selected = network.selected_parents(mask)
        new_labels = list(labels) + [None] * (count - network.size)
        active = set(edges)
        for (u, v), chain in chains.items():
            a, b = labels[u], labels[v]
            if selected[v] == u:
                path = paths[a][b]
                padded = path + [b] * (length + 1 - len(path))
                for w, state in zip(chain[1:-1], padded[1:-1]):
                    new_labels[w] = state
            else:
                for w in chain[1:-1]:
                    new_labels[w] = a
                active.remove((chain[-2], chain[-1]))
        assert all(a is not None for a in new_labels)
        value += sum((Q(matrix[new_labels[u]][new_labels[v]]) for u, v in active), Q(0))
        if j:
            value += transition_cost(history[j - 1], mask, transitions[j - 1])
        expanded.append(tuple(new_labels))
        active_by_site.append(frozenset(active))
    return {"vertices": count, "edges": tuple(edges), "edge_chains": chains,
            "assignments": tuple(expanded), "selected_edges": tuple(active_by_site),
            "direct_score": value, "completed_matrix": completed}


def reconstruct_subdivisions(n, r, columns, matrix, switch_penalty=0):
    """Optimum over arbitrary subdivisions of all reduced binary n,r skeletons."""
    completed, _ = shortest_completion(matrix)
    result = reconstruct(n, r, columns, completed, switch_penalty)
    one = ((Q(0), Q(switch_penalty)), (Q(switch_penalty), Q(0)))
    transitions = [[one] * r for _ in columns[1:]]
    expanded = expand_subdivision_history(result["network"], result["history"],
        result["assignments"], matrix, transitions)
    assert expanded["direct_score"] == result["score"]
    return {**result, "expanded_history": expanded}


if __name__ == "__main__":
    data = [[{0}, {0}, {1}, {1}], [{0}, {1}, {0}, {1}]]
    result = reconstruct(4, 1, data, [[0, 1], [1, 0]], Q(1, 4))
    for k in ("score", "history", "topologies", "pruned_topologies", "lower_bound"):
        print(k, result[k])
    print("parents", result["network"].parents)
