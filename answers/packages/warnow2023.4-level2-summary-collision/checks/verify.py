"""Exact graph, clade and six-port minimality checks for the WERN collision."""
from collections import defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial


def theta(lengths):
    """Leaves are 0..n-1, followed by two hubs and n interior port vertices."""
    n = sum(lengths) - 3
    first, second = n, n + 1
    offset = n + 2
    paths = []
    for length in lengths:
        interiors = tuple(range(offset, offset + length - 1))
        paths.append((first, *interiors, second))
        offset += length - 1
    core = tuple(edge for path in paths for edge in zip(path, path[1:]))
    pendant = tuple((i, n + 2 + i) for i in range(n))
    return n, core, pendant, tuple(paths)


def rooted_backbone(n, edges, root_edge):
    root = 2 * n + 2
    children = defaultdict(list)
    for a, b in edges:
        if (a, b) != root_edge:
            children[a].append(b)
            children[b].append(a)
    for a in root_edge:
        children[a].append(root)
        children[root].append(a)
    queue = [root]
    seen = {root}
    arcs = []
    for parent in queue:
        for child in children[parent]:
            if child not in seen:
                seen.add(child)
                queue.append(child)
                arcs.append((parent, child))
    if len(arcs) != len(edges) + 1:
        return None
    return root, tuple(arcs)


def is_temporal(arcs, contacts):
    """Test acyclicity after making the times at each contact pair equal."""
    quotient = {b: a for a, b in contacts}
    locate = lambda vertex: quotient.get(vertex, vertex)
    outgoing = defaultdict(set)
    indegree = {locate(x): 0 for arc in arcs for x in arc}
    for a, b in arcs:
        a, b = locate(a), locate(b)
        if b not in outgoing[a]:
            outgoing[a].add(b)
            indegree[b] += 1
    queue = [vertex for vertex, count in indegree.items() if count == 0]
    for a in queue:
        for b in outgoing[a]:
            indegree[b] -= 1
            if indegree[b] == 0:
                queue.append(b)
    return len(queue) == len(indegree)


def history_clades(n, root, arcs, contacts, labels):
    parent = {b: a for a, b in arcs}
    for history in product(range(3), repeat=2):
        switched = set(arcs)
        for (a, b), choice in zip(contacts, history):
            if choice == 0:
                continue
            if choice == 2:
                a, b = b, a
            switched.remove((parent[b], b))
            switched.add((a, b))
        children = defaultdict(list)
        for a, b in switched:
            children[a].append(b)
        all_clades, genetic_clades = set(), defaultdict(int)

        def visit(vertex):
            if vertex < n:
                return 1 << labels[vertex]
            mask = 0
            for child in children[vertex]:
                block = visit(child)
                if block:
                    all_clades.add(block)
                    if (vertex, child) in arcs:
                        genetic_clades[block] += 1
                mask |= block
            return mask

        assert visit(root) == (1 << n) - 1
        assert all_clades == genetic_clades.keys()
        yield history, genetic_clades


def split_sides(n, clades):
    full = (1 << n) - 1
    return {side for clade in clades for side in (clade, full ^ clade) if 0 < side < full}


def quartet_resolutions(n):
    for a, b, c, d in combinations(range(n), 4):
        for first, second, third in ((b, c, d), (c, b, d), (d, b, c)):
            pair = (1 << a) | (1 << first)
            yield pair, (1 << second) | (1 << third)


def quartet_signature(n, sides):
    acc = 0
    for i, (pair, other) in enumerate(quartet_resolutions(n)):
        if any(side & (pair | other) == pair for side in sides):
            acc |= 1 << i
    return acc


def canonical_theta(n, paths, permutation):
    labels = [tuple(permutation[vertex - n - 2] for vertex in path[1:-1]) for path in paths]
    return min(tuple(sorted(labels)), tuple(sorted(path[::-1] for path in labels)))


def labelled_distance(n, edges, labels, first, second):
    first, second = labels.index(first), labels.index(second)
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    queue, distance = deque([first]), {first: 0}
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            if y not in distance:
                distance[y] = distance[x] + 1
                queue.append(y)
    return distance[second]


def convex_support(n, rows):
    """Enumerate partitions obtained by cutting surviving genetic edges."""
    full = (1 << n) - 1
    support = set()
    for history in rows.values():
        profiles = {(full,)}
        for side in history:
            cuts = set()
            for profile in profiles:
                pieces = (part & mask for part in profile for mask in (side, full ^ side))
                cuts.add(tuple(sorted(x for x in pieces if x)))
            profiles.update(cuts)
        support.update(profiles)
    return support


def restrict(support, mask):
    return {tuple(sorted(x & mask for x in row if x & mask)) for row in support}


def check_observations(n, first, second):
    a, b = convex_support(n, first), convex_support(n, second)
    assert {x for x in a if len(x) <= 2} == {x for x in b if len(x) <= 2}
    for mask in range(1 << n):
        if mask.bit_count() <= 5:
            assert restrict(a, mask) == restrict(b, mask)
    observed = (3, 12, 48)
    assert observed in restrict(a, 63)
    assert observed not in restrict(b, 63)
    assert (3, 12, 112) in a and (3, 12, 112) not in b


def absence_determinant(arcs, contacts, labels):
    """Use exact products on the ancestral paths for one interior parameter point."""
    parent = {b: a for a, b in arcs}
    survival = {arc: Fraction(2 + k, 4 + k) for k, arc in enumerate(arcs)}
    moments = defaultdict(Fraction)
    for i, history in enumerate(product(range(3), repeat=2)):
        prob = Fraction(i + 1, 45)
        up = parent.copy()
        for (a, b), choice in zip(contacts, history):
            if choice == 1:
                up[b] = a
            if choice == 2:
                up[a] = b
        paths = {}
        for x in (0, 1, 3, 5):
            u = labels.index(x)
            path = set()
            while u in up:
                if (up[u], u) in survival:
                    path.add((up[u], u))
                u = up[u]
            paths[x] = path
        for x, y in product(paths, repeat=2):
            weight = prob
            for e in paths[x] | paths[y]:
                weight *= survival[e]
            moments[x, y] += weight
    def cov(x, y):
        return moments[x, y] - moments[x, x] * moments[y, y]
    return cov(3, 1) * cov(0, 5) - cov(3, 5) * cov(0, 1)


def check_masks():
    """Check the core colorings in the proof, including the covering property."""
    arms = [(0, 2, 3, 1), (0, 4, 5, 1), (0, 6, 7, 1)]
    edges = {tuple(sorted(e)) for row in arms for e in zip(row, row[1:])}
    # Entries specify the deleted edges for unused, forward and backward contact.
    middle = ((6, 7), (1, 7), (0, 6))
    options = (
        (((0, 2), (2, 3), (0, 4)),
         (142, 46, 170, 58, 202, 234, 178), (0, 1, 3, 4, 5, 5, 6)),
        (((4, 5), (1, 5), (0, 4)),
         (162, 46, 234, 142, 202, 186, 58), (0, 1, 2, 3, 5, 6, 7)),
    )
    impossible = {(9, 6), (33, 18), (36, 24)}
    assert impossible <= set(quartet_resolutions(6))
    for first, masks, codes in options:
        for mask, code in zip(masks, codes, strict=True):
            retained = edges - {first[code // 3], middle[code % 3]}
            assert sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in retained) == 1
        sides = split_sides(6, {mask >> 2 for mask in masks})
        for a, b in quartet_resolutions(6):
            observed = a | b
            complete = all((observed >> j) & 3 in (0, 3) for j in (0, 2, 4))
            if complete or observed & 1:
                assert any(side & observed == a for side in sides) == ((a, b) not in impossible)


def pooled(n, rows):
    """Recover positive class masses by subset inversion, then check by propagation."""
    d = Fraction(1, 1024)
    masks = range(1 << n)
    raw = [1 + x.bit_count()**2 for x in masks]
    target = [Fraction(w, sum(raw)) for w in raw]
    assert all(row.get(1 << i, 0) > 0 for row in rows.values() for i in range(n))
    # One occurrence of each singleton belongs to its pendant edge.
    interior = [[s for s, k in row.items() for _ in range(k - (s.bit_count() == 1))]
                for row in rows.values()]
    # The output is a bitwise union of the terminal bits and all internal gains.
    # Subset probabilities for the union factor because the terminal bits are independent of the rest.
    before = []
    for m in masks:
        contained = sum(target[x] for x in masks if not x & ~m)
        avoid = sum((1-d)**sum(bool(s & ~m) for s in row)
                    for row in interior) / len(interior)
        before.append(contained / avoid)
    for i in range(n):
        bit = 1 << i
        for m in masks:
            if m & bit:
                before[m] -= before[m ^ bit]
    # Invert the independent error on each terminal bit.
    q = before.copy()
    for i in range(n):
        bit = 1 << i
        for m in masks:
            if not m & bit:
                a, b = q[m], q[m | bit]
                q[m] = ((1-d)*a-d*b)/(1-2*d)
                q[m | bit] = ((1-d)*b-d*a)/(1-2*d)
    assert min(q) > 0 and sum(q) == 1
    terminal = [sum(q[b] * d**(a ^ b).bit_count() * (1-d)**(n-(a ^ b).bit_count())
                    for b in masks) for a in masks]
    assert terminal == before
    answer = [Fraction(0) for _ in masks]
    for row in interior:
        mass = terminal
        for s in row:
            updated = [(1-d)*p for p in mass]
            for m, p in enumerate(mass):
                updated[m | s] += d*p
            mass = updated
        for m in masks:
            answer[m] += mass[m]/len(interior)
    assert answer == target
    return q


def check_witness():
    n, core, pendant, paths = theta((2, 4, 4))
    root_edge = (7, 9)
    contacts = ((10, 11), (14, 15))
    graph = core + pendant
    root, arcs = rooted_backbone(n, tuple(e for e in graph if e not in contacts), root_edge)
    times = dict(enumerate((5, 5, 5, 5, 5, 5, 5, 1, 2, 1, 4, 4, 3, 2, 3, 3, 0)))
    assert len(times) == 17 and all(times[a] < times[b] for a, b in arcs)
    assert all(times[a] == times[b] for a, b in contacts)
    A, B = tuple(range(n)), (0, 5, 6, 3, 4, 1, 2)
    assert canonical_theta(n, paths, A) != canonical_theta(n, paths, B)
    assert labelled_distance(n, graph, A, 1, 3) == 4
    assert labelled_distance(n, graph, B, 1, 3) == 5
    first = dict(history_clades(n, root, arcs, contacts, A))
    second = dict(history_clades(n, root, arcs, contacts, B))
    first_clades = set().union(*(set(row) for row in first.values()))
    second_clades = set().union(*(set(row) for row in second.values()))
    assert len(first_clades) == 34 and first_clades == second_clades

    check_observations(n, first, second)
    assert pooled(n, first) != pooled(n, second)
    assert absence_determinant(arcs, contacts, A) > 0 > absence_determinant(arcs, contacts, B)

    # The three-state partition ab | cd | efg.
    blocks = {3, 12, 112}
    assert 12 in first[0, 1] and 112 in first[0, 1]
    assert all(len(blocks & split_sides(n, row)) <= 1 for row in second.values())

    # Equal one-origin marginal law with switch-conditioned gain allocation.
    probability = Fraction(1, 2000)
    for rows in (first, second):
        occurrence = {mask: sum(row.get(mask, 0) for row in rows.values()) for mask in first_clades}
        pattern = defaultdict(Fraction)
        for row in rows.values():
            event_mass = sum(probability * row[mask] / occurrence[mask] for mask in row)
            assert event_mass < Fraction(1, 9)
            pattern[0] += Fraction(1, 9) - event_mass
            for mask in row:
                pattern[mask] += probability * row[mask] / occurrence[mask]
        assert pattern == {0: 1 - len(first_clades) * probability,
                           **{mask: probability for mask in first_clades}}
    print("Verified clades, distances, supports, gain laws, covariance signs and pooled binary laws.")


def check_six():
    n, core, pendant, paths = theta((3, 3, 3))
    full = (1 << n) - 1
    original_quartets = tuple(quartet_resolutions(n))
    indices = {tuple(sorted(parts)): index for index, parts in enumerate(original_quartets)}
    relabellings = []
    for labels in permutations(range(n)):
        def relabel(mask):
            return sum(1 << labels[taxon] for taxon in range(n) if mask >> taxon & 1)
        lut = tuple(1 << indices[tuple(sorted((relabel(a), relabel(b))))]
                    for a, b in original_quartets)
        relabellings.append((canonical_theta(n, paths, labels), lut))
    by_signature = {}
    placements = 0
    for contacts in combinations(core, 2):
        (a, b), (c, d) = contacts
        if len({a, b, c, d}) < 4:
            continue
        backbone = tuple(edge for edge in core + pendant if edge not in contacts)
        for root_edge in backbone:
            rooted = rooted_backbone(n, backbone, root_edge)
            if rooted is None:
                continue
            root, arcs = rooted
            if not is_temporal(arcs, contacts):
                continue
            placements += 1
            sides = set()
            for _, row in history_clades(n, root, arcs, contacts, tuple(range(n))):
                for mask in row:
                    sides.update((mask, full ^ mask))
            signature = quartet_signature(n, sides)
            present = [i for i in range(len(original_quartets)) if signature >> i & 1]
            for graph, lut in relabellings:
                key = sum(lut[i] for i in present)
                assert by_signature.setdefault(key, graph) == graph
    for x, y in combinations(by_signature, 2):
        if (x & y) in (x, y):
            assert by_signature[x] == by_signature[y]
    assert placements == 135 and len(by_signature) == 780
    print(f"Six ports: {placements} temporal placements, {placements * factorial(n)} "
          f"labelled checks, {len(by_signature)} quartet signatures with containment checked.")


if __name__ == "__main__":
    check_witness()
    check_masks()
    check_six()
