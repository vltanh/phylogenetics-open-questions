"""Emit a DOT overlay for the non-tree-child network and a tree."""

from align import Network, align, overlay_dot


def example():
    leaves = {k: k for k in range(1, 5)}
    network = Network.from_arcs([
        ("r", "u"), ("r", "v"), ("r", "w"),
        ("u", 1), ("u", "A"), ("v", "A"), ("v", "B"),
        ("w", "B"), ("w", 4), ("A", 2), ("B", 3),
    ], leaves)
    tree = Network.from_arcs([
        ("R", "left"), ("R", "right"), ("left", 1),
        ("left", 2), ("right", 3), ("right", 4),
    ], leaves)
    return network, tree


if __name__ == "__main__":
    left, right = example()
    _, pairs = align(left, right, gap=2)
    print(overlay_dot(left, right, pairs), end="")
