"""Verify the fixed-profile reduction using exact split bitsets."""

from collections import Counter
from functools import cache
from itertools import combinations

CYCLE_SUPPORT = (
    frozenset((0, 1)), frozenset((2, 3)), frozenset((0, 4)),
    frozenset((1, 2)), frozenset((3, 4)),
)


def odd_subdivision(n, edges):
    colors = [0] * n
    new_edges = []
    for a, b in edges:
        internal = tuple(range(len(colors), len(colors) + 4))
        colors.extend((1, 2, 3, 4))
        path = (a, *internal, b)
        new_edges.extend(tuple(sorted(x)) for x in zip(path, path[1:]))
    return len(colors), tuple(new_edges), tuple(CYCLE_SUPPORT[c] for c in colors)


def join_blocks(blocks, clades):
    result = 0
    for b in blocks:
        assert not result & b
        result |= b
        if result.bit_count() >= 2:
            clades.add(result)
    return result


def binary_profile(n, edges, support, k, width):
    """Rooted binary clades encoded away from a common outgroup."""
    assert width >= k
    incident = [1 << v for v in range(n)]
    for i, (u, v) in enumerate(edges, n):
        assert not support[u] & support[v]
        incident[u] |= 1 << i
        incident[v] |= 1 << i

    private = [
        tuple(1 << (n + len(edges) + v * width + i) for i in range(width))
        for v in range(n)
    ]
    active = []
    for v in range(n):
        marker = incident[v]
        bank = set()
        for bit in private[v][:-1]:
            marker |= bit
            bank.add(marker)
        active.append(bank)

    pure = [set() for _ in range(n)]
    summary = []
    for i in range(k):
        used = 0
        blocks = []
        hierarchy = set()
        for v in range(n):
            if i in support[v]:
                items = [1 << j for j in range(n + len(edges)) if incident[v] >> j & 1]
                core = join_blocks(items, hierarchy)
                block = join_blocks((core, *private[v]), hierarchy)
            else:
                order = private[v][i:] + private[v][:i]
                introduced = set()
                block = join_blocks(order, introduced)
                pure[v].update(introduced - {block})
                hierarchy |= introduced
            assert not used & block
            blocks.append(block)
            used |= block

        total = n + len(edges) + n * width
        for j in range(total):
            if not used >> j & 1:
                blocks.append(1 << j)
        root = join_blocks(blocks, hierarchy)
        assert root == (1 << total) - 1
        hierarchy.remove(root)
        assert len(hierarchy) == total - 2
        assert all(compatible(a, b) for a, b in combinations(hierarchy, 2))
        summary.append(hierarchy)
    return summary, active, pure, private


def compatible(a, b):
    common = a & b
    return common == 0 or common == a or common == b


def max_weight(weights, conflicts):
    """Exact independent-set weight by deletion and component decomposition."""
    adjacency = [0] * len(weights)
    for a, b in conflicts:
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a

    @cache
    def solve(mask):
        if not mask:
            return 0
        component = mask & -mask
        pending = component
        while pending:
            bit = pending & -pending
            pending ^= bit
            new = adjacency[bit.bit_length() - 1] & mask & ~component
            component |= new
            pending |= new
        if component != mask:
            return solve(component) + solve(mask ^ component)
        v = max((i for i in range(len(weights)) if mask >> i & 1),
                key=lambda i: (adjacency[i] & mask).bit_count())
        remain = mask ^ (1 << v)
        return max(solve(remain), weights[v] + solve(remain & ~adjacency[v]))

    return solve((1 << len(weights)) - 1)


def exact_val(weights):
    splits = tuple(weights)
    return max_weight(
        tuple(weights[c] for c in splits),
        ((i, j) for i, j in combinations(range(len(splits)), 2)
         if not compatible(splits[i], splits[j])),
    )


def check_profile(n, edges, k, width, verify_optimum):
    vertices, expanded_edges, support = odd_subdivision(n, edges)
    prof, active, fillers, private = binary_profile(vertices, expanded_edges, support, k, width)
    weights = Counter(c for tree in prof for c in tree)
    weights = {c: w for c, w in weights.items() if w < k}
    conceptual = set().union(*active, *fillers)
    assert len(conceptual) == sum(len(s) for s in (*active, *fillers))
    assert all(len(row) == width - 1 and all(weights[c] == 2 for c in row) for row in active)
    assert all(len(row) == (k - 2) * (width - 2) and all(weights[c] == 1 for c in row)
               for row in fillers)
    residual = sum(w for c, w in weights.items() if c not in conceptual)
    total_bound = k * (3 * vertices + len(expanded_edges))
    assert residual <= total_bound

    expanded_set = set(expanded_edges)
    for u, v in combinations(range(vertices), 2):
        incompatible = (u, v) in expanded_set
        assert all(compatible(c, d) != incompatible for c in active[u] for d in active[v])

    # Check isolation and injective restriction to width+1 taxa in each group.
    for v in range(vertices):
        local = active[v] | fillers[v]
        keep = (1 << v) | sum(private[v])
        images = {s & keep for s in local}
        assert len(images) == len(local)
        assert all(2 <= s.bit_count() <= width for s in images)
        for s in fillers[v]:
            for u in range(vertices):
                if v != u:
                    assert all(compatible(s, c) for c in fillers[u] | active[u])

    if verify_optimum:
        a = max_weight([1] * n, edges)
        independent = a + 2 * len(edges)
        baseline = vertices * (width - 2)
        assert exact_val({c: weights[c] for c in conceptual}) == baseline + width * independent
        full = exact_val(weights)
        assert baseline + width * independent <= full <= baseline + width * independent + residual
    return residual


def small_graphs():
    checked = 0
    for n in range(1, 5):
        pairs = tuple(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = tuple(p for i, p in enumerate(pairs) if mask >> i & 1)
            vertices, paths, support = odd_subdivision(n, edges)
            direct = max_weight([1] * n, edges)
            assert max_weight([1] * vertices, paths) == direct + 2 * len(edges)
            assert all(not support[u] & support[v] for u, v in paths)
            checked += 1
    return checked


if __name__ == "__main__":
    checked = small_graphs()
    small_profiles = [
        (2, (), 5, 5),
        (2, ((0, 1),), 5, 5),
        (3, ((0, 1),), 6, 7),
        (3, ((0, 1), (1, 2)), 5, 5),
        (3, ((0, 1), (0, 2), (1, 2)), 5, 6),
    ]
    for instance in small_profiles:
        check_profile(*instance, verify_optimum=True)
    # Amplification-size replay without quadratic enumeration of all cross-bank pairs.
    n, edges, k = 3, ((0, 1), (1, 2)), 5
    vertices, paths, support = odd_subdivision(n, edges)
    width = 2 * k * (3 * vertices + len(paths)) + k + 1
    prof, active, fillers, _ = binary_profile(vertices, paths, support, k, width)
    occ = Counter(s for entry in prof for s in entry)
    assert all(occ[c] == 2 for row in active for c in row)
    assert all(occ[c] == 1 for row in fillers for c in row)
    reserved = set().union(*active, *fillers)
    assert sum(w for c, w in occ.items() if c not in reserved) < width
    print(f"Verified {checked} graph subdivisions, {len(small_profiles)} exact profile optima,")
    print("and the residual bound on a full amplification-size binary profile.")
