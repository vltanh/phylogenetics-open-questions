"""Refine an unrooted ASTRAL-X Newick tree against its binary input gene trees."""
import argparse
import json
from pathlib import Path
import re
import sys

from refine import refine


TOKEN = re.compile(r"\s+|\[[^\]]*\]|'(?:''|[^'])*'|[(),:;]|[^\s\[\]'(),:;]+")
PUNCTUATION = {"(", ")", ",", ":", ";"}


def trees(text):
    graph, labels, active = {}, {}, []
    state = "child"
    length = False

    def add(name=None):
        u = len(graph)
        graph[u] = set()
        if active:
            v = active[-1]
            graph[u].add(v)
            graph[v].add(u)
        elif u:
            raise ValueError("unexpected second root")
        if name is not None:
            labels[u] = name
        return u

    last = 0
    for m in TOKEN.finditer(text):
        if m.start() != last:
            raise ValueError("invalid Newick character")
        last = m.end()
        tok = m.group()
        if tok.isspace() or tok.startswith("["):
            continue
        if length:
            float(tok)
            length = False
            continue
        if tok == "(" and state == "child":
            active.append(add())
        elif tok not in PUNCTUATION and state == "child":
            add(tok[1:-1].replace("''", "'") if tok.startswith("'") else tok)
            state = "done"
        elif tok == ")" and state in ("done", "internal") and active:
            active.pop()
            state = "internal"
        elif tok not in PUNCTUATION and state == "internal":
            state = "done"  # Internal node annotations do not affect topology.
        elif tok == ":" and state in ("done", "internal"):
            length = True
            state = "done"
        elif tok == "," and state in ("done", "internal") and active:
            state = "child"
        elif tok == ";" and state in ("done", "internal") and not active:
            if len(set(labels.values())) != len(labels):
                raise ValueError("gene trees must have at most one copy of each taxon")
            for u in tuple(graph):
                if u not in labels and len(graph[u]) == 2:
                    a, b = graph.pop(u)
                    graph[a].remove(u)
                    graph[b].remove(u)
                    graph[a].add(b)
                    graph[b].add(a)
            if any(len(row) != (1 if v in labels else 3) for v, row in graph.items()):
                if len(graph) != 1 or len(labels) != 1:
                    raise ValueError("tree is not unrooted binary after degree-two suppression")
            yield graph, labels
            graph, labels = {}, {}
            state = "child"
        else:
            raise ValueError(f"unexpected token {tok!r} in Newick")
    if last != len(text) or graph or length:
        raise ValueError("incomplete or invalid Newick input")


def as_newick(graph, labels):
    root = next(v for v in graph if v not in labels)
    stack = [(root, None)]
    out = []
    while stack:
        item = stack.pop()
        if isinstance(item, str):
            out.append(item)
            continue
        u, p = item
        if u in labels:
            out.append("'" + labels[u].replace("'", "''") + "'")
            continue
        children = sorted(v for v in graph[u] if v != p)
        stack.append(")")
        for i, v in enumerate(reversed(children)):
            if i:
                stack.append(",")
            stack.append((v, u))
        stack.append("(")
    return "".join(out) + ";"


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("seed", type=Path)
    args.add_argument("genes", type=Path)
    args.add_argument("--max-moves", type=int)
    cfg = args.parse_args()
    tree, = trees(cfg.seed.read_text())
    graph, taxa = tree
    if len(taxa) < 3:
        raise ValueError("the seed requires at least three distinct taxa")
    with cfg.genes.open() as stream:
        # Read complete Newick trees from each nonempty line.
        genes = [gene for line in stream if line.strip() for gene in trees(line)]
    seed_taxa = set(taxa.values())
    observed_taxa = {name for _, names in genes for name in names.values()}
    if observed_taxa != seed_taxa:
        args.error("the union of the gene-tree taxa must equal the seed taxa")
    if cfg.max_moves is not None and cfg.max_moves < 0:
        args.error("--max-moves must be nonnegative")
    graph, steps, gain = refine(graph, taxa, genes, cfg.max_moves)
    print(as_newick(graph, taxa))
    print(json.dumps({"steps": steps, "quartet_gain": gain}), file=sys.stderr)


if __name__ == "__main__":
    main()
