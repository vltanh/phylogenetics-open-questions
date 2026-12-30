"""Read the manuscript trees, diagrams and switching table as data."""

import ast
import re
from itertools import combinations

import verify as v
import wiring as w


def decode_newick(text):
    leaves = []
    clades = []

    def visit(node):
        if type(node) == int:
            leaves.append(node)
            return 1 << (node - 1)
        assert len(node) == 2
        a, b = map(visit, node)
        assert a & b == 0
        clades.append(a | b)
        return a | b

    assert visit(ast.literal_eval(text.strip().rstrip(";"))) == 255
    assert sorted(leaves) == list(range(1, 9))
    return set(clades) - {255}


def read_graph(paper, name):
    nodes = {
        int(vx): (kind, int(lab))
        for kind, vx, lab in re.findall(
            r"\\node\[(\w+)\] \(" + name + r"(\d+)\) at \([^)]+\) \{(\d+)\};", paper
        )
    }
    graph = tuple(
        sorted(
            (int(x), int(y))
            for x, y in re.findall(
                r"\\draw\[[^\]]+\] \("
                + name
                + r"(\d+)\) [^\n]*\("
                + name
                + r"(\d+)\);",
                paper,
            )
        )
    )
    assert sorted(nodes) == list(range(len(nodes)))
    assert all(x < y for x, y in graph)
    assert len(set(graph)) == len(graph)
    leaves = tuple(
        sorted(
            (i, 1 << (lab - 1)) for i, (kind, lab) in nodes.items() if kind == "taxon"
        )
    )
    network = v.Network(len(nodes), graph, leaves)
    _parents, children, _order = v.topology(network)
    for idx, (kind, label) in nodes.items():
        if kind != "taxon":
            assert idx == label
            assert kind == ("fork" if len(children[idx]) == 2 else "joiner")
    return network


def table_entry(network, mask, word, u):
    parents, children, order = v.topology(network)
    retics = sorted(i for i in order if len(parents[i]) > 1)
    selected = {
        i: sorted(parents[i])[int(bit)] for i, bit in zip(retics, word, strict=True)
    }
    seen = dict(network.leaves)
    for i in reversed(order):
        if children[i]:
            child_masks = [seen[j] for j in children[i] if selected.get(j, i) == i]
            assert all(not a & b for a, b in combinations(child_masks, 2))
            seen[i] = sum(child_masks)
    assert 0 < u < network.size and seen[u] == mask


def main():
    root = v.HERE.parent
    paper = (root / "docs/paper.tex").read_text()
    src = root / "lean/CassThreeTrees"
    trees = (
        paper.split(r"\begin{verbatim}")[1]
        .split(r"\end{verbatim}")[0]
        .strip()
        .splitlines()
    )
    for nw, tr, key in zip(
        trees, w.w["trees"], ("firstTree", "secondTree", "thirdTree"), strict=True
    ):
        masks = w.clades(tr)
        assert decode_newick(nw) == set(masks)
        lean = re.search(
            r"def " + key + r" : List Cluster := (\[.*\])",
            (src / "Defs.lean").read_text(),
        )[1]
        assert ast.literal_eval(lean) == masks
    g3 = read_graph(paper, "fig")
    g4 = read_graph(paper, "out")
    assert v.simple_level(g3) == 3 and v.simple_level(g4) == 4
    assert g3.arcs == tuple(
        sorted((i, j) for i, r in enumerate(w.w["figure_children"]) for j in r)
    )
    assert g3.leaves == tuple(
        sorted((u, t) for t, u in zip(v.TAXA, w.w["figure_leaves"], strict=True))
    )
    graph = w.replay(w.clusters, v.TAXA, w.w["level_four_slots"], True)
    diagram = (src / "Defs.lean").read_text()
    order = ast.literal_eval(
        re.search(r"def finalOrder : List Nat :=\s*(\[.*\])", diagram)[1]
    )
    indexed = w.numbered(v.clean(graph.graph()), [v - int(v > 5) for v in order])
    assert indexed == g4
    profile = (src / "Defs.lean").read_text()
    for key, graph in [("figureNetwork", g3), ("properTraceNetwork", None)]:
        block = profile.split("def " + key + " : Network := {", 1)[1].split("}", 1)[0]
        edges, labels = block.split("labels := #")
        rows = ast.literal_eval(edges.split("children := #")[1].strip())
        values = ast.literal_eval(labels.strip())
        if graph is None:
            steps = tuple((v.mask(x), i, j) for x, i, j in w.w["cass4_proper_trace"])
            direct = v.clean(
                v.replay_sequence(frozenset(w.clusters), v.TAXA, steps, True)
            )
            graph = w.numbered(direct, v.topology(direct)[2])
        assert len(rows) == len(values) == graph.size
        assert graph.arcs == tuple((i, j) for i, r in enumerate(rows) for j in r)
        assert graph.leaves == tuple((i, x) for i, x in enumerate(values) if x)
    seen = []
    for digits, left, i, right, j in re.findall(
        r"^([1-8]+)&([01]{3})&(\d+)&([01]{4})&(\d+)", paper, re.MULTILINE
    ):
        mask = v.mask(map(int, digits))
        table_entry(g3, mask, left, int(i))
        table_entry(g4, mask, right, int(j))
        seen.append(mask)
    assert seen == w.clusters
    print("Manuscript trees, network edges, labels and switching table verified.")


if __name__ == "__main__":
    main()
