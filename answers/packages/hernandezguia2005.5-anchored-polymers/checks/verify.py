#!/usr/bin/env python3
"""Finite graph checks and a reference exact counter for anchored polymer paths."""
from functools import lru_cache
from itertools import combinations, groupby, product
from random import Random


def bits(mask):
    while mask:
        single = mask & -mask
        yield single
        mask ^= single


def components(graph):
    """Kosaraju with explicit stacks."""
    reverse = [[] for _ in graph]
    for v, neighbors in enumerate(graph):
        for w in neighbors:
            reverse[w].append(v)
    seen = set()
    finish = []
    for root in range(len(graph)):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            vertex, children = stack[-1]
            child = next(children, None)
            if child is None:
                finish.append(vertex)
                stack.pop()
            elif child not in seen:
                seen.add(child)
                stack.append((child, iter(graph[child])))
    atom = [-1] * len(graph)
    parts = []
    for root in reversed(finish):
        if atom[root] >= 0:
            continue
        atom[root] = len(parts)
        vertices = [root]
        for v in vertices:
            for w in reverse[v]:
                if atom[w] < 0:
                    atom[w] = atom[root]
                    vertices.append(w)
        parts.append(sum(1 << v for v in vertices))
    return atom, parts


def compile_constraints(rows, weak, strict, equal, forbidden):
    n = sum(map(len, rows))
    strict = list(strict) + [(x, y) for r in rows for x, y in zip(r, r[1:])]
    weak = list(weak) + [(x, y) for x, y in equal] + [(y, x) for x, y in equal]
    graph = [[] for _ in range(n)]
    for x, y in weak + strict:
        graph[x].append(y)
    atom, parts = components(graph)
    if any(atom[x] == atom[y] for x, y in strict + list(forbidden)):
        return None
    return (parts, [(1 << atom[x], 1 << atom[y]) for x, y in weak if atom[x] != atom[y]],
            [(1 << atom[x], 1 << atom[y]) for x, y in strict],
            [(1 << atom[x]) | (1 << atom[y]) for x, y in forbidden])


def columns_after(compiled, done):
    parts, weak, strict, forbidden = compiled
    left = ((1 << len(parts)) - 1) ^ done
    eligible = left
    for x, y in strict:
        if x & left:
            eligible &= ~y
    column = eligible
    while column:
        if (all(not (y & column) or x & (done | column) for x, y in weak)
                and all(column & pair != pair for pair in forbidden)):
            yield column
        column = (column - 1) & eligible


def expand_column(parts, column):
    return sum(parts[b.bit_length() - 1] for b in bits(column))


def count_and_sample(compiled, rng=None):
    parts = compiled[0]
    all_atoms = (1 << len(parts)) - 1

    @lru_cache(None)
    def completions(done):
        if done == all_atoms:
            return 1
        return sum(completions(done | c) for c in columns_after(compiled, done))

    total = completions(0)
    if rng is None:
        return total, None
    done = 0
    result = []
    while done != all_atoms:
        rank = rng.randrange(completions(done))
        for column in columns_after(compiled, done):
            count = completions(done | column)
            if rank < count:
                result.append(expand_column(parts, column))
                done |= column
                break
            rank -= count
    return total, tuple(result)


def minimum_energy(rows, compiled, substitution, gap, isolated):
    """Exact paired automata for gaps in projected columns."""
    parts = compiled[0]
    all_atoms = (1 << len(parts)) - 1
    masks = [sum(1 << x for x in row) for row in rows]
    pairs = list(combinations(masks, 2))

    @lru_cache(None)
    def walk(done, runs):
        if done == all_atoms:
            return isolated * sum(run in (1, 3) for run in runs)
        scores = []
        for column in columns_after(compiled, done):
            residues = expand_column(parts, column)
            cost = 0
            new_runs = []
            for (x_mask, y_mask), run in zip(pairs, runs):
                x, y = residues & x_mask, residues & y_mask
                if not (x or y):
                    new_runs.append(run)
                    continue
                if x and y:
                    cost += substitution(x.bit_length() - 1, y.bit_length() - 1)
                    next_run = 0
                else:
                    side = 1 if x else 3
                    cost += gap
                    next_run = side + (run in (side, side + 1))
                if run in (1, 3) and next_run != run + 1:
                    cost += isolated
                new_runs.append(next_run)
            scores.append(cost + walk(done | column, tuple(new_runs)))
        return min(scores)

    return walk(0, (0,) * len(pairs))


def direct_energy(rows, path, substitution, gap, isolated):
    where = positions(path)
    cost = 0
    for xrow, yrow in combinations(rows, 2):
        x = {where[v]: v for v in xrow}
        y = {where[v]: v for v in yrow}
        projected = sorted(x.keys() | y.keys())
        for side, entries in groupby(projected, key=lambda i: 0 if i in x and i in y
                                     else 1 if i in x else -1):
            if side == 0:
                cost += sum(substitution(x[i], y[i]) for i in entries)
            else:
                length = sum(1 for _ in entries)
                cost += gap * length + isolated * (length == 1)
    return cost


def row_paths(rows):
    """Enumerate row-mask polymer paths independently of the constraint compiler."""
    @lru_cache(None)
    def walk(prefixes):
        available = [i for i, j in enumerate(prefixes) if j < len(rows[i])]
        if not available:
            return ((),)
        out = []
        for k in range(1, len(available) + 1):
            for selected in combinations(available, k):
                column = sum(1 << rows[i][prefixes[i]] for i in selected)
                next_prefixes = tuple(j + (i in selected) for i, j in enumerate(prefixes))
                out += [(column,) + tail for tail in walk(next_prefixes)]
        return tuple(out)
    return walk((0,) * len(rows))


def positions(path):
    return {b.bit_length() - 1: i for i, column in enumerate(path) for b in bits(column)}


def feasible(path, weak, strict, equal, forbidden):
    loc = positions(path)
    return (all(loc[x] <= loc[y] for x, y in weak)
            and all(loc[x] < loc[y] for x, y in strict)
            and all(loc[x] == loc[y] for x, y in equal)
            and all(loc[x] != loc[y] for x, y in forbidden))


def edits(path, atoms, native):
    """Generate substitutions, then let the verifier reject infeasible states."""
    for i, c in enumerate(path):
        for a in atoms:
            if c & a == a and c != a:
                tail = path[i + 1:]
                yield path[:i] + (a, c ^ a) + tail
                yield path[:i] + (c ^ a, a) + tail
    atom_set = set(atoms)
    for i, (c, d) in enumerate(zip(path, path[1:])):
        prefix, tail = path[:i], path[i + 2:]
        if c in atom_set or d in atom_set:
            yield prefix + (c | d,) + tail
        if not native:
            yield prefix + (d, c) + tail
        else:
            for a in bits(c):
                if a != c:
                    yield prefix + (c ^ a, d | a) + tail
            for a in bits(d):
                if a != d:
                    yield prefix + (c | a, d ^ a) + tail


def connected_sets(states, atoms, native):
    remaining = set(states)
    groups = []
    edge_count = 0
    while remaining:
        root = remaining.pop()
        group = {root}
        todo = [root]
        for state in todo:
            neighbors = set(edits(state, atoms, native)) & states
            neighbors.discard(state)
            edge_count += len(neighbors)
            for nxt in neighbors:
                assert state in set(edits(nxt, atoms, native))
                if nxt in remaining:
                    remaining.remove(nxt)
                    group.add(nxt)
                    todo.append(nxt)
                else:
                    assert nxt in group
        groups.append(group)
    return groups, edge_count


def check_instance(rows, all_paths, weak, strict, equal, forbidden):
    accepted = {p for p in all_paths if feasible(p, weak, strict, equal, forbidden)}
    compiled = compile_constraints(rows, weak, strict, equal, forbidden)
    if not accepted:
        assert compiled is None
        return 0, 0, 0
    assert compiled is not None
    atoms = compiled[0]
    count, sample = count_and_sample(compiled, Random(7))
    assert count == len(accepted) and sample in accepted

    def substitution(x, y):
        return (3*x + 5*y) % 7 - 2

    assert minimum_energy(rows, compiled, substitution, 3, 5) == min(
        direct_energy(rows, p, substitution, 3, 5) for p in accepted)
    repaired, edges = connected_sets(accepted, atoms, native=False)
    assert len(repaired) == 1
    native_count = 0
    if not (weak or strict or forbidden):
        row_atoms = [1 << v for row in rows for v in row]
        groups, _ = connected_sets(accepted, row_atoms, native=True)
        anchored_mask = sum(a for a in atoms if a.bit_count() > 1)

        def skeleton(path):
            return tuple(c & anchored_mask for c in path if c & anchored_mask)

        expected = {}
        for state in accepted:
            expected.setdefault(skeleton(state), set()).add(state)
        assert {frozenset(g) for g in groups} == {frozenset(g) for g in expected.values()}
        native_count = len(groups)
    return len(accepted), edges, native_count


def main():
    n_instances = n_feasible = n_states = n_edges = n_components = 0
    for rows in [((0,), (1,), (2,), (3,)), ((0, 1), (2, 3), (4,)),
                 ((0, 1), (2,), (3,), (4,)), ((0,), (1,), (2,))]:
        all_paths = row_paths(rows)
        cross = [(x, y) for i, row in enumerate(rows) for later in rows[i + 1:]
                 for x in row for y in later]
        tests = [((), (), [pair for pair, b in zip(cross, chosen) if b], ())
                 for chosen in product((0, 1), repeat=len(cross))]
        if len(rows) == 3 and all(len(r) == 1 for r in rows):
            for relations in product(range(7), repeat=len(cross)):
                weak, strict, equal, forbidden = [], [], [], []
                for (x, y), rel in zip(cross, relations):
                    if rel == 1:
                        weak.append((x, y))
                    elif rel == 2:
                        weak.append((y, x))
                    elif rel == 3:
                        strict.append((x, y))
                    elif rel == 4:
                        strict.append((y, x))
                    elif rel == 5:
                        equal.append((x, y))
                    elif rel == 6:
                        forbidden.append((x, y))
                tests.append((weak, strict, equal, forbidden))
        tests += [([(0, 1), (1, 0)], (), (), [(0, 1)])]
        for test in tests:
            states, edges, native = check_instance(rows, all_paths, *test)
            n_instances += 1
            n_feasible += states > 0
            n_states += states
            n_edges += edges
            n_components += native
    witness = ((0,), (1,), (2,), (3,))
    assert check_instance(witness, row_paths(witness), (), (), [(0, 1), (2, 3)], ()) == (3, 6, 3)
    for m in range(5):
        rows = (tuple(range(2*m+1)), tuple(range(2*m+1, 4*m+2)))
        equal = [(2*j+1, 2*m+2+2*j) for j in range(m)]
        assert count_and_sample(compile_constraints(rows, (), (), equal, ()))[0] == 3 ** (m+1)
    print(f"{n_instances} instances, {n_feasible} feasible, {n_states} feasible paths")
    print(f"{n_edges} directed atomic edges and {n_components} native components checked")
    print("Four-residue obstruction and five universal-anchor count examples passed.")


if __name__ == "__main__":
    main()
