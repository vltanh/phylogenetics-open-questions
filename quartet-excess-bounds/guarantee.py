"""Construct the componentwise quartet excess certificate from the chor2001.3-quartet-above-average solver."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

candidate = Path(__file__).resolve().parents[1] / "chor2001.3-quartet-above-average" / "quartet.py"
spec = spec_from_file_location("above_average_quartet", candidate)
q = module_from_spec(spec)
spec.loader.exec_module(q)

def components(n, data):
    """Partition active supports and their taxa by hypergraph connectivity."""
    parent = list(range(n))
    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for four in data:
        for a in four[1:]:
            parent[root(a)] = root(four[0])
    groups = {}
    for a in range(n):
        groups.setdefault(root(a), []).append(a)
    partitions = {r: {} for r in groups}
    for four, row in data.items():
        partitions[root(four[0])][four] = row
    return [(taxa, partitions[r]) for r, taxa in groups.items()]


def component_bound(taxa, rows):
    """Lower bound on three times the excess after rounding to the score lattice."""
    s = len(taxa)
    gain = (s - s % 2 + 47)//48
    weight = sum(map(sum, rows.values()))
    return gain + (-weight - gain) % 3


def relabel_tree(tree, labels):
    # A caterpillar may be deeper than the interpreter's recursion limit.
    stack, built = [(tree, False)], []
    while stack:
        node, visited = stack.pop()
        if visited:
            right, left = built.pop(), built.pop()
            built.append((left, right))
        elif isinstance(node, tuple):
            stack.extend(((node, True), (node[1], False), (node[0], False)))
        else:
            built.append(labels[node])
    return built[0]


def component_witness(taxa, rows):
    index = {v: j for j, v in enumerate(taxa)}
    data = {tuple(index[v] for v in f): weights for f, weights in rows.items()}
    coeff, _ = q.polynomial(data)
    n = len(taxa)
    # Choose block 11 on an even number of vertices. Its two coordinate sums vanish.
    target = (1 << (2 * (n - n % 2))) - 1
    bits = q.rank_coloring(coeff, target=target)
    colors = [(bits >> (2*i)) & 3 for i in range(n)]
    return relabel_tree(q.lift_coloring(colors, data), taxa)


def certificate(n, data):
    """Return a tree and a certified lower bound on three times its excess.

    data maps normalized active four-sets on consecutive integer taxa to
    their three matching weights. All taxa must occur.
    """
    if n < 4 or not data:
        raise ValueError("provide at least one active quartet support")
    groups = components(n, data)
    if any(not rows for _, rows in groups):
        raise ValueError("use consecutively numbered active taxa")
    tree = q.comb(component_witness(taxa, rows) for taxa, rows in groups)
    return tree, sum(component_bound(taxa, rows) for taxa, rows in groups)
