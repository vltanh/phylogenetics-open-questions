"""A plain subcubic graph for an unrestricted trivalent isomorphism routine."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from blob_iso import graph_type


def plain_graph(core, palette):
    """Return the uncoloured graph after adding the marker spine and encoding colours."""
    tags = sorted(core.links)
    nodes = list(core.rows)
    ids = {u: j for j, u in enumerate(nodes)}
    marks = {t: len(nodes) + j for j, t in enumerate(tags)}
    colours = [("free", core.colours[v][0]) for v in nodes] + [("pin",)] * len(tags)
    paths = []

    def pair(x, y, weight):
        i = len(colours)
        paths.extend(((x, i), (i, i + 1), (i + 1, y)))
        ties, outwards, inwards = weight
        colours.extend((("incidence", ties, outwards), ("incidence", ties, inwards)))

    if not tags or not nodes:
        raise ValueError("An active boundary and a nonempty core are required")
    for u in nodes:
        for tag, weight in core.colours[u][1]:
            pair(ids[u], marks[tag], weight)
        for v, weight in core.rows[u].items():
            if ids[u] < ids[v]:
                pair(ids[u], ids[v], weight)
    for j, tag in enumerate(tags):
        i = len(colours)
        colours.append(("start",) if j == 0 else ("spine",))
        paths.append((i, marks[tag]))
        if j:
            paths.append((i - 1, i))

    # The only adjacent degree-three pairs are the centres of these paths.
    total = len(colours)
    edges = []
    for x, y in paths:
        i = total
        total += 4
        edges.extend(((x, i), (i, i + 1), (i + 1, i + 2), (i + 2, i + 3), (i + 3, y)))
        for code, endpoint in ((i + 1, x), (i + 2, y)):
            length = palette.setdefault(colours[endpoint], 3 + len(palette))
            edges.append((code, total))
            edges.extend((j, j + 1) for j in range(total, total + length - 1))
            total += length
    result = graph_type()(n=total, edges=edges)
    assert result.is_connected() and result.is_simple() and max(result.degree()) <= 3
    return result


def plain_count(left, right):
    if left.frame != right.frame or left.links.keys() != right.links.keys():
        return 0
    if not left.rows or not right.rows:
        return int(not left.rows and not right.rows)
    palette = {}
    first = plain_graph(left, palette)
    second = plain_graph(right, palette)
    return first.count_automorphisms() if first.isomorphic_bliss(second) else 0
