"""Polynomial column kernel and solution lifting for pure parsimony."""

from itertools import combinations


def basis_indices(vectors):
    """Indices of a basis chosen from bit-packed binary vectors."""
    pivots = {}
    chosen = []
    for index, vector in enumerate(vectors):
        while vector:
            pivot = vector.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vector
                chosen.append(index)
                break
            vector ^= pivots[pivot]
    return tuple(chosen)


def feature_columns(rows, basis_rows):
    monomials = [
        variables for degree in range(1, 4) for variables in combinations(basis_rows, degree)
    ]
    for column in zip(*rows):
        features = [all(column[row] == 2 for row in variables) for variables in monomials]
        for value in column:
            features.append(value == 1)
            features.extend(value == 1 and column[row] == 2 for row in basis_rows)
        yield sum(1 << index for index, bit in enumerate(features) if bit)


def kernel(rows, budget):
    """Return (projected rows, retained columns), or None when the input is rejected."""
    rows = tuple(dict.fromkeys(rows))
    if not rows:
        return (), ()
    if len(rows) > budget * (budget + 1) // 2:
        return None
    masks = (sum(1 << j for j, value in enumerate(row) if value == 2) for row in rows)
    basis_rows = basis_indices(masks)
    if len(basis_rows) >= budget:
        return None
    columns = basis_indices(feature_columns(rows, basis_rows))
    reduced = tuple(dict.fromkeys(tuple(row[j] for j in columns) for row in rows))
    return reduced, columns


def lifted_column(rows, vertex_pairs, column):
    """Lift a deleted column using its graph edge differences and fixed bits."""
    vertices = {vertex for pair in vertex_pairs for vertex in pair}
    adjacency = {vertex: [] for vertex in vertices}
    for row, (left, right) in zip(rows, vertex_pairs):
        change = int(row[column] == 2)
        adjacency[left].append((right, change))
        adjacency[right].append((left, change))

    offset, root = {}, {}
    for vertex in vertices:
        if vertex in offset:
            continue
        offset[vertex] = 0
        root[vertex] = vertex
        stack = [vertex]
        while stack:
            current = stack.pop()
            for neighbor, change in adjacency[current]:
                bit = offset[current] ^ change
                if neighbor in offset:
                    assert offset[neighbor] == bit
                    continue
                offset[neighbor] = bit
                root[neighbor] = vertex
                stack.append(neighbor)

    root_bit = {}
    for row, (left, _) in zip(rows, vertex_pairs):
        value = row[column]
        if value != 2:
            bit = value ^ offset[left]
            assert root_bit.setdefault(root[left], bit) == bit
    return {vertex: offset[vertex] ^ root_bit.get(root[vertex], 0) for vertex in vertices}


def lift(rows, columns, projected_pairs):
    """Expand a valid reduced explanation indexed by each projected genotype row."""
    if not rows:
        return ()
    vertex_pairs = [projected_pairs[tuple(row[j] for j in columns)] for row in rows]
    expanded = {vertex: 0 for pair in vertex_pairs for vertex in pair}
    kept = {j: index for index, j in enumerate(columns)}
    for j in range(len(rows[0])):
        if j in kept:
            bits = {vertex: (vertex >> kept[j]) & 1 for vertex in expanded}
        else:
            bits = lifted_column(rows, vertex_pairs, j)
        for vertex, bit in bits.items():
            expanded[vertex] |= bit << j
    return tuple((expanded[left], expanded[right]) for left, right in vertex_pairs)
