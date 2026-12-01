"""Count TreeNet maps exactly by child-outlet signatures on a finite species DAG."""

from collections import deque
from dataclasses import dataclass
from math import prod
from typing import Hashable


@dataclass(frozen=True)
class Gene:
    event: str
    children: tuple["Gene", ...] = ()
    species: Hashable | None = None

    @classmethod
    def leaf(cls, species):
        return cls("leaf", species=species)

    @classmethod
    def speciation(cls, *children):
        return cls("speciation", tuple(children))

    @classmethod
    def duplication(cls, *children):
        return cls("duplication", tuple(children))


@dataclass(frozen=True)
class Position:
    kind: str
    identifier: Hashable


@dataclass(frozen=True)
class Result:
    count: int
    witness: dict[tuple[int, ...], Position] | None


def _host_data(vertices, arcs):
    vertex_ids = {x: i for i, x in enumerate(vertices)}
    if not vertices or len(vertex_ids) != len(vertices):
        raise ValueError("host vertices must be distinct and nonempty")
    v_count = len(vertices)
    tails, heads = [], []
    adjacent = [set() for _ in vertices]
    degrees_in = [0] * v_count
    for x, y in arcs:
        if x not in vertex_ids or y not in vertex_ids:
            raise ValueError("arc endpoint outside the host vertex list")
        i, j = vertex_ids[x], vertex_ids[y]
        tails.append(i)
        heads.append(j)
        if j not in adjacent[i]:
            adjacent[i].add(j)
            degrees_in[j] += 1
    queue = deque(i for i in range(v_count) if not degrees_in[i])
    order = []
    while queue:
        i = queue.popleft()
        order.append(i)
        for j in adjacent[i]:
            degrees_in[j] -= 1
            if not degrees_in[j]:
                queue.append(j)
    if len(order) != v_count:
        raise ValueError("the host must be acyclic")

    reach = [{i} for i in range(v_count)]
    for i in reversed(order):
        for j in adjacent[i]:
            reach[i].update(reach[j])

    # Each row records no outlet, one outlet (the child vertex), or several.
    no_outlet, several = -1, -2
    outlets = []
    for children in adjacent:
        row = [no_outlet] * v_count
        for child in children:
            for target in reach[child]:
                row[target] = child if row[target] == no_outlet else several
        outlets.append(row)
    return vertex_ids, tails, heads, adjacent, reach, outlets


def _gene_order(gene):
    """Make every input occurrence a distinct position, even for repeated subtrees."""
    nodes = [gene]
    child_ids = []
    for g in nodes:
        if g.event == "leaf":
            if g.children:
                raise ValueError("gene leaf cannot have daughters")
        elif g.event not in ("speciation", "duplication") or len(g.children) < 2:
            raise ValueError("a gene event needs a recognized type and at least two daughters")
        first = len(nodes)
        child_ids.append(range(first, first + len(g.children)))
        nodes.extend(g.children)
    return nodes, child_ids


def count_reconciliations(vertices, arcs, gene, *, witness=False, speciation_vertices=None):
    """Return the number of distinct maps and, optionally, one example.

    A witness uses tuples of zero-based child indices, with () denoting the
    gene root. A host arc position is identified by its index in 'arcs'.
    Parallel arcs remain distinct. The default permits every host vertex with
    two distinct outlets as a speciation placement. On the source's species
    networks these are tree vertices. For a general DAG a designated
    subset can be supplied to impose a more restrictive convention.
    """
    vertices, arcs = tuple(vertices), tuple(arcs)
    ids, tails, heads, adjacent, reach, outlets = _host_data(vertices, arcs)
    v_count = len(vertices)
    starts = [*range(v_count), *tails]
    ends = [*range(v_count), *heads]
    positions = tuple([Position("vertex", v) for v in vertices] +
                      [Position("arc", i) for i in range(len(arcs))])
    if speciation_vertices is None:
        permitted = range(v_count)
    else:
        labels = tuple(dict.fromkeys(speciation_vertices))
        if any(v not in ids for v in labels):
            raise ValueError("speciation vertex outside the host")
        permitted = [ids[v] for v in labels]
    allowed = [i for i in permitted if len(adjacent[i]) >= 2]
    nodes, children = _gene_order(gene)
    table = [{} for _ in nodes]
    choices = [{} for _ in nodes] if witness else None
    for i in reversed(range(len(nodes))):
        node, daughters = nodes[i], children[i]
        if node.event == "leaf":
            if node.species not in ids or adjacent[ids[node.species]]:
                raise ValueError("a gene leaf must map to a host leaf")
            table[i][ids[node.species]] = 1
            continue

        is_spec = node.event == "speciation"
        parents = allowed if is_spec else range(v_count, len(positions))
        for parent in parents:
            # Tuples eligible with respect to ancestry at this parent.
            # Equality can occur only on a duplication arc, whose child
            # root must then also be a duplication by its event table.
            reach_from_parent = reach[ends[parent]]
            valid = [[(p, c) for p, c in table[j].items()
                      if (p == parent and not is_spec) or
                      (p != parent and starts[p] in reach_from_parent)]
                     for j in daughters]
            if not all(valid):
                continue
            total = prod(sum(c for _, c in child) for child in valid)
            if is_spec:
                occupancy = outlets[parent]
                solitary = []
                for child in valid:
                    bins = {}
                    for p, c in child:
                        outlet = occupancy[ends[p]]
                        if outlet >= 0:
                            bins[outlet] = bins.get(outlet, 0) + c
                    solitary.append(bins)
                total -= sum(prod(bins.get(w, 0) for bins in solitary) for w in adjacent[parent])
            if not total:
                continue
            table[i][parent] = total
            if choices is not None:
                chosen = [child[0][0] for child in valid]
                if is_spec:
                    first = occupancy[ends[chosen[0]]]
                    if first >= 0 and all(occupancy[ends[p]] == first for p in chosen):
                        # Every failing tuple belongs to a single singleton bin.
                        # Positive count guarantees that one choice can leave that bin.
                        j, p = next((j, p) for j, child in enumerate(valid)
                                    for p, _ in child if occupancy[ends[p]] != first)
                        chosen[j] = p
                choices[i][parent] = chosen

    total = sum(table[0].values())
    assignment = None
    if choices is not None and total:
        assignment = {}
        stack = [(0, next(iter(table[0])), ())]
        while stack:
            i, position, path = stack.pop()
            assignment[path] = positions[position]
            if children[i]:
                stack.extend((j, p, path + (k,)) for k, (j, p) in
                             enumerate(zip(children[i], choices[i][position])))
    return Result(total, assignment)
