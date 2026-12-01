"""Independent checks of both finite obstructions. Python 3.10+, OR-Tools 9.15."""
from itertools import combinations, permutations, product
from ortools.sat.python import cp_model


def seven(forest):
    """Allow four arbitrary forests using all graphic-matroid rank inequalities."""
    n = 7
    edges = list(combinations(range(n), 2))
    model = cp_model.CpModel()
    tree = [[model.new_bool_var(f"edge_{j}_{a}_{b}") for a, b in edges] for j in range(4)]
    codes = []
    for row in tree:
        model.add(sum(row) <= n - 1)
        codes.append(sum((1 << i) * x for i, x in enumerate(row)))
    for left, right in zip(codes, codes[1:]):
        model.add(left <= right)
    for size in range(2, n):
        for subset in combinations(range(n), size):
            inside = [i for i, (a, b) in enumerate(edges) if a in subset and b in subset]
            forest_witness = sum(edges[i] in forest for i in inside) == size - 1
            witnesses = []
            for row in tree:
                count = sum(row[i] for i in inside)
                model.add(count <= size - 1)
                if not forest_witness:
                    witness = model.new_bool_var("")
                    model.add(count == size - 1).only_enforce_if(witness)
                    witnesses.append(witness)
            if not forest_witness:
                model.add_bool_or(witnesses)
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 4
    status = solver.solve(model)
    if status != cp_model.INFEASIBLE:
        raise RuntimeError(f"seven vertices, forest {forest}: {solver.status_name(status)}")
    print(f"seven vertices, forest {forest}: INFEASIBLE", flush=True)


def eight():
    """Enumerate seven-edge subsets. Intersect row-support bitsets for the fifth tree."""
    vertices = tuple(range(8))
    edges = tuple(combinations(vertices, 2))
    triple_index = {t: j for j, t in enumerate(combinations(vertices, 3))}
    full_pairs, full_triples = (1 << 28) - 1, (1 << 56) - 1
    edge_masks, triple_masks, doubles = [], [], []
    for chosen in combinations(range(28), 7):
        components = list(range(8))
        adj = [[] for _ in vertices]
        for i in chosen:
            a, b = edges[i]
            ca, cb = components[a], components[b]
            if ca == cb or len(adj[a]) == 4 or len(adj[b]) == 4:
                break
            adj[a].append(b)
            adj[b].append(a)
            components = [ca if c == cb else c for c in components]
        else:
            count = sum(len(v) * (len(v) - 1) // 2 for v in adj)
            if count < 8:
                continue
            pairs = sum(1 << i for i in chosen)
            triples = sum(1 << triple_index[tuple(sorted((a, b, c)))]
                          for a, neighbors in enumerate(adj) for b, c in combinations(neighbors, 2))
            if count == 12:
                doubles.append((pairs, triples))
            edge_masks.append(pairs)
            triple_masks.append(triples)
    ntrees = len(edge_masks)
    support = [bytearray((ntrees + 7) // 8) for _ in range(84)]
    for i, (pairs, triples) in enumerate(zip(edge_masks, triple_masks)):
        remaining = (pairs << 56) | triples
        while remaining:
            bit = remaining & -remaining
            support[bit.bit_length() - 1][i // 8] |= 1 << (i % 8)
            remaining ^= bit
    support = [int.from_bytes(bits, "little") for bits in support]

    first_edges, first_triples = doubles[0]
    # Compute the actual automorphisms from adjacency, independent of labels.
    orig = [edges[i] for i in range(28) if first_edges >> i & 1]
    centers = sorted(v for v in vertices if sum(v in e for e in orig) == 4)
    leaves = [[v for v in vertices if v not in centers and tuple(sorted((v, c))) in orig]
              for c in centers]
    rank = {mask: i for i, (mask, _) in enumerate(doubles)}
    edge_id = {edge: i for i, edge in enumerate(edges)}
    actions = []
    for a, b, swap in product(permutations(leaves[0]), permutations(leaves[1]), (False, True)):
        image = list(range(8))
        for side in range(2):
            image[centers[side]] = centers[side ^ swap]
            for x, y in zip(leaves[side], (a, b)[side ^ swap]):
                image[x] = y
        perm_edges = [1 << edge_id[tuple(sorted((image[x], image[y])))] for x, y in edges]
        actions.append([rank[sum(perm_edges[j] for j in range(28) if mask >> j & 1)]
                        for mask, _ in doubles])
    seen = set()
    prefixes = fourths = 0
    for b, c in combinations(range(1, len(doubles)), 2):
        if (b, c) in seen:
            continue
        triple_union = first_triples | doubles[b][1] | doubles[c][1]
        if triple_union.bit_count() < 32:
            continue
        seen.update(tuple(sorted((action[b], action[c]))) for action in actions)
        prefixes += 1
        pair_union = first_edges | doubles[b][0] | doubles[c][0]
        demand = full_triples ^ triple_union
        for i, fourth in enumerate(triple_masks):
            missing = demand & ~fourth
            if missing.bit_count() > 12:
                continue
            fourths += 1
            missing |= (full_pairs & ~(pair_union | edge_masks[i])) << 56
            possible = (1 << ntrees) - 1
            while missing and possible:
                bit = missing & -missing
                possible &= support[bit.bit_length() - 1]
                missing ^= bit
            if possible:
                raise RuntimeError("a fifth covering tree exists")
    print(f"eight vertices: {ntrees} trees, {len(doubles)} double-stars, "
          f"{prefixes} prefixes, {fourths} fourth trees, zero completions", flush=True)


if __name__ == "__main__":
    seven({(0, 1), (1, 2)})
    seven({(0, 1), (2, 3)})
    eight()
