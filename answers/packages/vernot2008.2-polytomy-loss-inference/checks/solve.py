#!/usr/bin/env python3
"""Exact unit-cost combined-loss inference for Vernot PCCs.

Input is JSON. Component mode: {"species_children":["A",...],
"component":[["A","C"],["B","C"]]}. Full-tree mode:
{"species":["A",["B","C","D"]], "gene":["A",["B","C"]]}.
Internal species nodes may have any arity >=2; gene trees must be binary.
Gene leaves may also be {"gene":"copy1", "species":"A"}.

The main implementation never enumerates missing-species subsets. The optional
--all mode lazily emits optimal PCC histories by the proved local-choice rules.
No third-party packages are required. This is independently checked Python,
not code extracted from Lean.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
import itertools
import json
import sys
from typing import Any, Iterator


def subsets(mask: int) -> Iterator[int]:
    """All subsets, used only for enumerating different optimal outputs."""
    current = mask
    while True:
        yield current
        if current == 0:
            break
        current = (current - 1) & mask


@dataclass
class PCC:
    edge: int
    support: int
    universe: int
    left: PCC | None = None
    right: PCC | None = None
    kind: str = "leaf"
    need_left: int = 0
    need_right: int = 0
    base: int = 0
    free: int = 0

    def value(self, incoming: int) -> int:
        return self.base + int(bool(incoming & ~self.free))


def join(left: PCC, right: PCC, edge: int) -> PCC:
    if left.universe != right.universe:
        raise ValueError("PCC children must use the same species alphabet")
    universe = left.universe
    support = left.support | right.support
    node = PCC(edge, support, universe, left, right)
    if left.support & right.support:
        node.kind = "duplication"
        node.need_left = support & ~left.support
        node.need_right = support & ~right.support
        paid_l = bool(node.need_left & ~left.free)
        paid_r = bool(node.need_right & ~right.free)
        node.base = left.base + right.base + int(paid_l) + int(paid_r)
        node.free = (universe if paid_l else left.free) & (universe if paid_r else right.free)
    else:
        node.kind = "split"
        node.base = left.base + right.base
        node.free = left.free | right.free
    return node


def parse_component(tree: Any, alphabet: list[str], edge: int = 0) -> PCC:
    if len(set(alphabet)) != len(alphabet):
        raise ValueError("Species-child names must be distinct")
    index = {name: i for i, name in enumerate(alphabet)}
    universe = (1 << len(alphabet)) - 1
    counter = itertools.count(edge + 1)
    result: dict[int, PCC] = {}
    tasks = [(tree, edge, None)]
    while tasks:
        value, ident, children = tasks.pop()
        if children is not None:
            result[ident] = join(result[children[0]], result[children[1]], ident)
        elif isinstance(value, str):
            if value not in index:
                raise ValueError(f"Unknown species child {value!r}")
            result[ident] = PCC(ident, 1 << index[value], universe)
        else:
            if not isinstance(value, list) or len(value) != 2:
                raise ValueError("A component is a species label or a two-element child list")
            left_id, right_id = next(counter), next(counter)
            tasks.append((value, ident, (left_id, right_id)))
            tasks.append((value[1], right_id, None))
            tasks.append((value[0], left_id, None))
    return result[edge]


def one_history(node: PCC, incoming: int) -> tuple[tuple[int, int], ...]:
    """Construct one optimum with one append buffer and integer edge IDs."""
    pending = [(node, incoming)]
    losses = []
    while pending:
        current, state = pending.pop()
        if state & ~current.universe or state & current.support:
            raise ValueError("Incoming losses must be absent in this component")
        if current.kind == "leaf":
            if state:
                losses.append((current.edge, state))
            continue
        left, right = current.left, current.right
        assert left is not None and right is not None
        kept = 0 if state & ~current.free else state
        if state != kept:
            losses.append((current.edge, state & ~kept))
        if current.kind == "duplication":
            to_left, to_right = kept | current.need_left, kept | current.need_right
        else:
            to_left = kept & left.free
            to_right = kept & ~to_left
        pending.append((right, to_right))
        pending.append((left, to_left))
    return tuple(losses)


def local_choices(node: PCC, incoming: int) -> Iterator[tuple[int, int, int]]:
    """(kept, left incoming, right incoming), with every optimum once.

    The formulas avoid rejected powerset candidates: every generated choice
    extends to a complete optimal history.
    """
    if node.kind == "leaf":
        return
    left, right = node.left, node.right
    assert left is not None and right is not None
    if node.kind == "duplication":
        paid_l = bool(node.need_left & ~left.free)
        paid_r = bool(node.need_right & ~right.free)
        a = node.universe if paid_l else left.free
        b = node.universe if paid_r else right.free
        if not incoming & ~node.free:
            yield incoming, incoming | node.need_left, incoming | node.need_right
        else:
            for kept in subsets(incoming & node.free):
                yield kept, kept | node.need_left, kept | node.need_right
            if bool(incoming & ~a) != bool(incoming & ~b):
                yield incoming, incoming | node.need_left, incoming | node.need_right
        return
    if not incoming & ~(left.free | right.free):
        forced_left = incoming & ~right.free
        optional = incoming & left.free & right.free
        for take_left in subsets(optional):
            to_left = forced_left | take_left
            yield incoming, to_left, incoming & ~to_left
        return
    # Above-edge loss: outside the union of free sets is necessarily lost.
    width = (node.universe.bit_length() + 7) // 8
    raw_in = incoming.to_bytes(width, "little")
    raw_l = left.free.to_bytes(width, "little")
    raw_r = right.free.to_bytes(width, "little")
    positions = [i for i in range(node.universe.bit_length()) if raw_in[i // 8] & (1 << (i % 8))]
    menus = [tuple([0] + ([1] if raw_l[i // 8] & (1 << (i % 8)) else [])
                    + ([2] if raw_r[i // 8] & (1 << (i % 8)) else [])) for i in positions]
    for assignment in itertools.product(*menus):
        left_bytes, right_bytes = bytearray(width), bytearray(width)
        for i, choice in zip(positions, assignment):
            if choice == 1:
                left_bytes[i // 8] |= 1 << (i % 8)
            elif choice == 2:
                right_bytes[i // 8] |= 1 << (i % 8)
        to_left = int.from_bytes(left_bytes, "little")
        to_right = int.from_bytes(right_bytes, "little")
        yield to_left | to_right, to_left, to_right
    # No above-edge loss, with the left child paying the only extra unit.
    for to_right in subsets(incoming & right.free):
        yield incoming, incoming & ~to_right, to_right
    # No above-edge loss, with the right child paying the only extra unit.
    for to_left in subsets(incoming & left.free):
        yield incoming, to_left, incoming & ~to_left


def all_histories(node: PCC, incoming: int) -> Iterator[tuple[tuple[int, int], ...]]:
    """Iterative DFS over complete choices; copy only one finished output.

    Fixed preorder indices avoid recursive tuple concatenation and path strings.
    All choices are extendible, so backtracking visits O(n) nodes per output.
    """
    nodes = []
    stack = [node]
    while stack:
        current = stack.pop()
        nodes.append(current)
        if current.kind != "leaf":
            assert current.left is not None and current.right is not None
            stack.extend([current.right, current.left])
    index = {current.edge: i for i, current in enumerate(nodes)}
    if len(index) != len(nodes):
        raise ValueError("Component edge IDs must be unique")
    states = [0] * len(nodes)
    states[0] = incoming
    losses = [0] * len(nodes)
    choices = [None] * len(nodes)

    def options(current, state):
        if state & ~current.universe or state & current.support:
            raise ValueError("Incoming losses must be absent in this component")
        if current.kind == "leaf":
            yield state, 0, 0
        else:
            for kept, to_left, to_right in local_choices(current, state):
                yield state & ~kept, to_left, to_right

    position = 0
    while position >= 0:
        if position == len(nodes):
            yield tuple((current.edge, losses[i]) for i, current in enumerate(nodes) if losses[i])
            position -= 1
            continue
        current = nodes[position]
        if choices[position] is None:
            choices[position] = options(current, states[position])
        try:
            lost, to_left, to_right = next(choices[position])
        except StopIteration:
            choices[position] = None
            position -= 1
            continue
        losses[position] = lost
        if current.kind != "leaf":
            states[index[current.left.edge]] = to_left
            states[index[current.right.edge]] = to_right
        position += 1
        if position < len(nodes):
            choices[position] = None


def names(mask: int, alphabet: list[str]) -> list[str]:
    raw = mask.to_bytes((len(alphabet) + 7) // 8, "little")
    return [name for i, name in enumerate(alphabet) if raw[i // 8] & (1 << (i % 8))]


def format_history(history: tuple[tuple[int, int], ...], alphabet: list[str]) -> list[dict[str, Any]]:
    return [{"gene_edge": edge, "species_children": names(mask, alphabet)} for edge, mask in history]


@dataclass(eq=False)
class Tree:
    ident: int
    parent: Tree | None
    depth: int
    children: tuple[Tree, ...] = ()
    label: str = ""
    species: str = ""


def parse_tree(data: Any, gene: bool) -> Tree:
    counter = itertools.count()
    def create(value, parent):
        ident = next(counter)
        depth = 0 if parent is None else parent.depth + 1
        if isinstance(value, str):
            return Tree(ident, parent, depth, label=value, species=value), None
        if isinstance(value, dict) and "children" not in value:
            if not gene or "species" not in value:
                raise ValueError("Only gene leaves may use a gene/species object")
            return Tree(ident, parent, depth, label=str(value.get("gene", value["species"])),
                        species=str(value["species"])), None
        children = value.get("children") if isinstance(value, dict) else value
        if not isinstance(children, list) or len(children) < 2 or (gene and len(children) != 2):
            raise ValueError("Species nodes need >=2 children; gene nodes need exactly two")
        label = str(value.get("name", "")) if isinstance(value, dict) else ""
        return Tree(ident, parent, depth, label=label), children
    root, values = create(data, None)
    pending = [(root, values)] if values is not None else []
    while pending:
        node, values = pending.pop()
        records = [create(value, node) for value in values]
        node.children = tuple(child for child, _ in records)
        pending.extend((child, payload) for child, payload in reversed(records) if payload is not None)
    return root


def walk(tree: Tree) -> Iterator[Tree]:
    pending = [tree]
    while pending:
        current = pending.pop()
        yield current
        pending.extend(reversed(current.children))


def lca(a: Tree, b: Tree) -> Tree:
    while a.depth > b.depth:
        a = a.parent
    while b.depth > a.depth:
        b = b.parent
    while a is not b:
        a, b = a.parent, b.parent
    return a


def first_child(ancestor: Tree, target: Tree) -> Tree:
    if target is ancestor:
        raise ValueError("Expected a strict descendant")
    while target.parent is not ancestor:
        if target.parent is None:
            raise ValueError("Mapping is not an ancestral descendant")
        target = target.parent
    return target


def reconcile(species_data: Any, gene_data: Any) -> dict[str, Any]:
    """Full tree wrapper around the original fixed-loss/PCC decomposition.

    Tree storage, traversal, and gene-edge IDs are linear-size. Species LCA
    and first-child queries use parent/depth pointers in O(h_S) time.
    The formal proof covers PCC optimization and its literal child-state bridge;
    this parser, preprocessing, and fixed-loss wrapper are checked Python.
    """
    species = parse_tree(species_data, False)
    gene = parse_tree(gene_data, True)
    species_nodes = {v.ident: v for v in walk(species)}
    gene_order = list(walk(gene))
    species_leaves = [v for v in species_nodes.values() if not v.children]
    species_by_name = {v.label: v for v in species_leaves}
    if len(species_by_name) != len(species_leaves):
        raise ValueError("Species leaf labels must be unique")
    mapping: dict[int, Tree] = {}
    occupied: dict[int, set[int]] = {}
    duplication: dict[int, bool] = {}
    def child_occupancy(parent_species: Tree, child: Tree) -> set[int]:
        target = mapping[child.ident]
        return occupied[child.ident] if target is parent_species else {first_child(parent_species, target).ident}
    for v in reversed(gene_order):
        if not v.children:
            if v.species not in species_by_name:
                raise ValueError(f"Gene species {v.species!r} is not in the species tree")
            mapping[v.ident] = species_by_name[v.species]
            occupied[v.ident] = {mapping[v.ident].ident}
            duplication[v.ident] = False
        else:
            mapping[v.ident] = lca(mapping[v.children[0].ident], mapping[v.children[1].ident])
            a, b = [child_occupancy(mapping[v.ident], c) for c in v.children]
            occupied[v.ident] = a | b
            duplication[v.ident] = bool(a & b)
    def species_name(ident: int) -> str:
        node = species_nodes[ident]
        return node.label or f"S{ident}"
    fixed: list[dict[str, Any]] = []
    for v in gene_order:
        if v.parent is None:
            continue
        parent = v.parent
        sp, sg = mapping[parent.ident], mapping[v.ident]
        if duplication[parent.ident] and len(sp.children) == 2:
            missing = occupied[parent.ident] - child_occupancy(sp, v)
            if missing:
                fixed.append({"gene_edge": v.ident,
                              "species_children": [species_name(c.ident) for c in sp.children if c.ident in missing],
                              "kind": "binary_duplication"})
        if sp is not sg:
            retained = sg
            while retained.parent is not sp:
                intermediate = retained.parent
                if intermediate is None:
                    raise ValueError("Nonancestral LCA mapping")
                missing = {c.ident for c in intermediate.children} - {retained.ident}
                if missing:
                    fixed.append({"gene_edge": v.ident,
                                  "species_children": [species_name(c.ident) for c in intermediate.children if c.ident in missing],
                                  "kind": "skipped_species"})
                retained = intermediate
    components: list[dict[str, Any]] = []
    for v in gene_order:
        s = mapping[v.ident]
        if len(s.children) < 3:
            continue
        if v.parent is not None and mapping[v.parent.ident] is s:
            continue
        alphabet = [species_name(c.ident) for c in s.children]
        index = {c.ident: i for i, c in enumerate(s.children)}
        universe = (1 << len(s.children)) - 1
        built: dict[int, PCC] = {}
        pending = [(v, False)]
        while pending:
            current, visited = pending.pop()
            target = mapping[current.ident]
            if target is not s:
                exit_child = first_child(s, target)
                built[current.ident] = PCC(current.ident, 1 << index[exit_child.ident], universe)
            elif not visited:
                pending.append((current, True))
                pending.extend((c, False) for c in reversed(current.children))
            else:
                built[current.ident] = join(built[current.children[0].ident],
                                           built[current.children[1].ident], current.ident)
        root = built[v.ident]
        incoming = universe & ~root.support
        witness = one_history(root, incoming)
        assert len(witness) == root.value(incoming)
        components.append({"component_root": v.ident, "species_polytomy": species_name(s.ident),
                           "minimum": root.value(incoming), "base": root.base,
                           "free_missing_species": names(root.free & ~root.support, alphabet),
                           "losses": format_history(witness, alphabet)})
    return {"minimum_combined_losses": len(fixed) + sum(x["minimum"] for x in components),
            "required_duplications": sum(duplication.values()), "fixed_losses": fixed,
            "components": components,
            "gene_leaves": [{"id": v.ident, "gene": v.label, "species": v.species}
                            for v in gene_order if not v.children],
            "scope": "Vernot unit-cost per-edge combined losses; no common binary species refinement is imposed"}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", default="-", help="JSON file, or - for stdin")
    parser.add_argument("--all", action="store_true", help="stream all optimal component histories (JSON lines)")
    parser.add_argument("--limit", type=int, default=None, help="stop after this many histories in --all mode")
    args = parser.parse_args()
    if args.limit is not None and args.limit < 0:
        parser.error("--limit must be nonnegative")
    source = sys.stdin if args.input == "-" else open(args.input, encoding="utf-8")
    with source:
        data = json.load(source)
    if "component" not in data:
        if args.all:
            parser.error("--all currently accepts component inputs")
        print(json.dumps(reconcile(data["species"], data["gene"]), indent=2))
        return
    alphabet = data["species_children"]
    root = parse_component(data["component"], alphabet)
    incoming = root.universe & ~root.support
    if "incoming" in data:
        wanted = set(data["incoming"])
        if not wanted <= set(alphabet):
            parser.error("Unknown species in incoming list")
        raw = bytearray((len(alphabet) + 7) // 8)
        for i, name in enumerate(alphabet):
            if name in wanted:
                raw[i // 8] |= 1 << (i % 8)
        incoming = int.from_bytes(raw, "little")
    if incoming & root.support:
        parser.error("Incoming losses must be absent from all component exits")
    if args.all:
        outputs = all_histories(root, incoming)
        if args.limit is not None:
            outputs = itertools.islice(outputs, args.limit)
        for history in outputs:
            print(json.dumps({"minimum": root.value(incoming), "losses": format_history(history, alphabet)}))
    else:
        history = one_history(root, incoming)
        assert len(history) == root.value(incoming)
        print(json.dumps({"minimum": root.value(incoming), "base": root.base,
                          "free_missing_species": names(root.free & ~root.support, alphabet),
                          "losses": format_history(history, alphabet)}, indent=2))


if __name__ == "__main__":
    main()
