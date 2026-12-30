#!/usr/bin/env python3
"""Build a rooted network from a labelled binary tree and MAPLE SPRTA metadata."""

import argparse
import csv
from fractions import Fraction
import json
from pathlib import Path
import re


# Bracket comments without nesting, single-quoted labels with doubled quotes.
TOKEN = re.compile(r"\s*(\[[^\[\]]*\]|[(),:;]|'(?:[^']|'')*'|[^\s\[\](),:;']+)")


def tokens(text):
    i = 0
    while i < len(text):
        match = TOKEN.match(text, i)
        if not match:
            raise ValueError(f"invalid Newick near character {i}")
        item = match[1]
        i = match.end()
        if not item.startswith("["):
            yield item
    yield None


def newick(text):
    """Read a rooted binary topology. Distinct labels identify incoming branches."""
    stream = tokens(text.strip())
    tok = next(stream)
    frames, children = [], {}
    while True:
        if tok == "(":
            frames.append([])
            tok = next(stream)
            continue
        if tok == ")":
            if not frames or len(frames[-1]) != 2:
                raise ValueError("expected a binary fork")
            sons = frames.pop()
            tok = next(stream)
        else:
            sons = []
        if not tok or tok in {"(", ")", ",", ":", ";"}:
            raise ValueError("each branch, including the stem, needs a label")
        x = tok[1:-1].replace("''", "'") if tok.startswith("'") else tok
        if not x or x in children:
            raise ValueError(f"empty or duplicate branch label {x!r}")
        children[x] = sons
        tok = next(stream)
        if tok == ":":
            length = next(stream)
            if not length or not re.fullmatch(
                    r"[+-]?(?:\d+\.?\d*|\.\d+)(?:[eE][+-]?\d+)?", length):
                raise ValueError("bad branch length")
            tok = next(stream)
        if not frames:
            if tok != ";" or next(stream) is not None:
                raise ValueError("expected a single Newick tree ending with a semicolon")
            return x, children
        frames[-1].append(x)
        if tok == ",":
            if len(frames[-1]) > 1:
                raise ValueError("multifurcation requires an explicit binary resolution")
            tok = next(stream)
            if tok == ")":
                raise ValueError("missing sibling")
        elif tok != ")":
            raise ValueError("expected sibling or closing parenthesis")


def score(value):
    """Read a probability from a decimal or a rational string."""
    try:
        p = Fraction(str(value))
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"invalid support {value!r}") from exc
    if not 0 <= p <= 1:
        raise ValueError("support must lie in [0,1]")
    return p


def maple(file):
    """MAPLE's supportTo on y lists the clades x that could move onto y."""
    records = csv.DictReader(file, delimiter="\t", quoting=csv.QUOTE_NONE)
    if not {"strain", "support", "supportTo"} <= set(records.fieldnames or []):
        raise ValueError("expected MAPLE columns strain, support and supportTo")
    current, proposals = {}, []
    for rec in records:
        y = rec["strain"]
        if not y or y in current or rec["supportTo"] is None or rec["support"] is None:
            raise ValueError(f"missing field or duplicate row at {y!r}")
        current[y] = score(rec["support"]) if rec["support"] else None
        if rec["supportTo"]:
            for item in rec["supportTo"].split(","):
                x, _, value = item.rpartition(":")
                if not x:
                    raise ValueError("expected a clade:score pair")
                proposals.append((x, y, score(value)))
    return current, proposals


def traversal(root, children):
    """Preorder and half-open subtree intervals."""
    order, start, stop = [], {}, {}
    stack = [(root, False)]
    while stack:
        x, leave = stack.pop()
        if leave:
            stop[x] = len(order)
            continue
        if x in start or x not in children or len(children[x]) not in (0, 2):
            raise ValueError("invalid rooted binary tree")
        start[x] = len(order)
        order.append(x)
        stack.append((x, True))
        stack.extend((y, False) for y in reversed(children[x]))
    if len(order) != len(children):
        raise ValueError("unreachable branch")
    return order, start, stop


def build(root, children, current, proposals, threshold, lower_only=False):
    """Return the marked network as a topological list of gates.

    A row [v,p] records the support edge p to v. A row [v,p,q] adds a
    switch that can read from q instead. Branch labels are opaque strings.
    """
    tau = score(threshold)
    if tau == 0:
        raise ValueError("the support threshold must be positive")
    order, start, stop = traversal(root, children)
    heads = {x: [] for x in order}
    tails = {x: [] for x in order}
    moves = []
    for x, y, value in proposals:
        p = score(value)
        if p < tau:
            continue
        if x not in start or y not in start:
            raise ValueError(f"unknown branch in move {x!r} onto {y!r}")
        if start[x] <= start[y] < stop[x]:
            raise ValueError(f"destination lies inside moved clade {x!r}")
        old = current.get(x)
        if old is not None:
            old = score(old)
        if lower_only:
            if old is None:
                raise ValueError(f"missing backbone support at {x!r}")
            if p >= old:
                continue
        e = str(len(moves))
        heads[x].append(e)
        tails[y].append(e)
        moves.append(dict(clade=x, destination=y, support=str(p),
                          backbone=None if old is None else str(old)))
    gates, terminals, first = [], {}, {}
    for x in reversed(order):
        if children[x]:
            first[x] = first[children[x][0]]
        else:
            first[x] = x
            terminals["L:" + x] = x
    above = {root: "#"}
    for x in order:
        prev = above[x]
        for e in tails[x]:
            gates.append(["T:" + e, prev])
            prev = "T:" + e
        gates.append(["U:" + x, prev])
        for child in children[x]:
            above[child] = "U:" + x
    # The right child's midpoint belongs immediately before its head chain.
    above = {root: "U:" + first[root]}
    for x in order:
        prev = above[x]
        if prev.startswith("M:"):
            gates.append([prev, "U:" + first[x], "L:" + prev[2:]])
        for e in heads[x]:
            gates.append(["H:" + e, prev, "T:" + e])
            prev = "H:" + e
        gates.append(["L:" + x, prev])
        if children[x]:
            left, right = children[x]
            above[left] = "L:" + x
            above[right] = "M:" + x
    return dict(stem="#", root=root, children=children, threshold=str(tau),
                lower_only=lower_only, moves=moves, gates=gates, terminals=terminals)


def witness(network, chosen):
    """Switch to the extra parents for an admissible batch of move indices."""
    moves = network["moves"]
    chosen = set(chosen)
    if any(type(e) is not int or not 0 <= e < len(moves) for e in chosen):
        raise ValueError("invalid move index")
    cuts = {moves[e]["clade"] for e in chosen}
    targets = {moves[e]["destination"] for e in chosen}
    if len(cuts) != len(chosen):
        raise ValueError("multiple moves of the same clade")
    active = {"H:" + str(e) for e in chosen}
    stack = [(network["root"], False)]
    while stack:
        x, inside = stack.pop()
        if x in cuts:
            if inside:
                raise ValueError("nested moved clades")
            inside = True
        if inside and x in targets:
            raise ValueError("destination inside a moved clade")
        sons = network["children"][x]
        if inside and sons:
            active.add("M:" + x)
        stack.extend((y, inside) for y in sons)
    return active


def displayed(network, chosen=()):
    """Read a switch choice, prune dead branches and suppress unary vertices."""
    active = witness(network, chosen)
    children = {network["stem"]: []}
    for row in network["gates"]:
        v, parent = row[:2]
        children[row[2] if v in active else parent].append(v)
        children[v] = []
    value = {}
    for v in reversed(children):
        surviving = [value[y] for y in children[v] if value[y] is not None]
        if not surviving:
            value[v] = network["terminals"].get(v)
        elif len(surviving) == 1:
            value[v] = surviving[0]
        else:
            value[v] = tuple(surviving)
    return value[network["stem"]]


def tree_text(tree):
    parts, stack = [], [(tree, False)]
    while stack:
        item, literal = stack.pop()
        if literal:
            parts.append(item)
        elif isinstance(item, str):
            parts.append("'" + item.replace("'", "''") + "'")
        else:
            left, right = item
            stack.extend([(")", True), (right, False), (",", True), (left, False), ("(", True)])
    return "".join(parts) + ";"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path)
    parser.add_argument("metadata", type=Path)
    parser.add_argument("--threshold", required=True)
    parser.add_argument("--lower-only", action="store_true",
                        help="require support strictly below that of the original placement")
    parser.add_argument("--display", nargs="*", type=int, metavar="INDEX",
                        help="emit an ordered Newick tree for the given zero-based moves")
    args = parser.parse_args()
    tree = newick(args.tree.read_text(encoding="utf-8"))
    with args.metadata.open(encoding="utf-8", newline="") as table:
        data = maple(table)
    network = build(*tree, *data, args.threshold, args.lower_only)
    if args.display is None:
        print(json.dumps(network, ensure_ascii=False, indent=2))
    else:
        print(tree_text(displayed(network, args.display)))


if __name__ == "__main__":
    main()
