"""Display independent target trees in successive layers above pendant taxa."""

from direct import choose, expand, valid
from one_transfer import indexed_tree


def schedule(tree):
    """Return a representative and an ancestor-first list of events."""
    if isinstance(tree, int):
        return tree, []
    a, left = schedule(tree[0])
    b, right = schedule(tree[1])
    return a, [(a, b)] + left + right


def layers(tree, targets, model):
    """Return an augmentation and choices for strict, co-parent or dual time."""
    if model not in ("both", "coparent", "vertical"):
        raise ValueError("Unsupported clock type.")
    arcs, root, _ = indexed_tree(tree)
    along = {v: [] for _, v in arcs if isinstance(v, int)}
    assignments = []
    k = 0
    for target in targets:
        _, events = schedule(target)
        active = 0
        for a, b in events:
            active |= 1 << k
            along[a].append(2*k)
            if model == "coparent":
                along[b].append(2*k+2)
            along[b].append(2*k+1)
            if model == "coparent":
                along[a].append(2*k+3)
            k += 2 if model == "coparent" else 1
        assignments.append(active)
    route = [(edge, along[edge[1]]) for edge in arcs if edge[1] in along]
    vertical, transfers = expand(arcs, route, k, spacers=(model == "both"))
    assert valid(vertical, transfers, model)
    if model == "coparent":
        assert valid(vertical, transfers, "paths")
    return root, [choose(vertical, transfers, m) for m in assignments]
