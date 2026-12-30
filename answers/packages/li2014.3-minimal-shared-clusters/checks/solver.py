"""Minimum common sibling unions, using literal rooted trees and overlap graphs.

An input object looks like {"left": nested_tree, "right": nested_tree, "weights": {label: nat}}.
A leaf is a string. An internal node is a list of at least two children.
The optional --sequence mode repeatedly chooses a minimum-cardinality cluster.
The stem root labelled rho is omitted. It changes none of the sibling unions.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Hashable
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class Tree:
    children: tuple[Tree, ...] = ()
    label: frozenset[str] | None = None

    def support(self) -> frozenset[frozenset[str]]:
        if self.label is not None:
            return frozenset((self.label,))
        return frozenset(x for child in self.children for x in child.support())

    def external(self) -> Any:
        if self.label is not None:
            names = sorted(self.label)
            return names[0] if len(names) == 1 else {"contracted": names}
        return [child.external() for child in self.children]


def parse_tree(value: Any) -> Tree:
    seen: set[str] = set()

    def visit(item: Any) -> Tree:
        if isinstance(item, str):
            if not item or item in seen:
                raise ValueError("Leaf labels must be nonempty and unique in each tree")
            seen.add(item)
            return Tree(label=frozenset((item,)))
        if not isinstance(item, list) or len(item) < 2:
            raise ValueError("Every internal node must have at least two children")
        return Tree(children=tuple(visit(child) for child in item))

    return visit(value)


def parent_maps(tree: Tree) -> list[tuple[tuple[int, ...], dict[Hashable, int]]]:
    result: list[tuple[tuple[int, ...], dict[Hashable, int]]] = []

    def visit(node: Tree, path: tuple[int, ...]) -> frozenset[Hashable]:
        if node.label is not None:
            return frozenset((node.label,))
        assignments: dict[Hashable, int] = {}
        for i, child in enumerate(node.children):
            for leaf in visit(child, path + (i,)):
                assignments[leaf] = i
        result.append((path, assignments))
        return frozenset(assignments)

    visit(tree, ())
    return result


def overlap_atoms(
    taxa: frozenset[Hashable], left: dict[Hashable, int], right: dict[Hashable, int]
) -> list[frozenset[Hashable]]:
    """Safe connected components of the literal two child-fiber incidence maps.

    Each child fiber is joined by a star. A graph traversal costs linear time.
    clique edges and all child-subset pairs are never materialized.
    """
    adjacency = {x: [] for x in taxa}
    for assignment in (left, right):
        first: dict[int, Hashable] = {}
        for x, child in assignment.items():
            if child in first:
                y = first[child]
                adjacency[x].append(y)
                adjacency[y].append(x)
            else:
                first[child] = x
    seen: set[Hashable] = set()
    safe = []
    for start in taxa:
        if start in seen:
            continue
        component = {start}
        seen.add(start)
        pending = [start]
        while pending:
            x = pending.pop()
            for y in adjacency[x]:
                if y not in seen:
                    seen.add(y)
                    component.add(y)
                    pending.append(y)
        if all(x in left and x in right for x in component):
            safe.append(frozenset(component))
    return safe


def local_best(
    atoms: list[frozenset[Hashable]], weights: dict[Hashable, int]
) -> frozenset[Hashable] | None:
    candidates = [a for a in atoms if len(a) >= 2]
    # A running pair of minima avoids sorting the singleton fibers.
    cheapest: list[Hashable] = []
    for atom in atoms:
        if len(atom) == 1:
            x = next(iter(atom))
            if not cheapest or weights[x] < weights[cheapest[0]]:
                cheapest.insert(0, x)
            elif len(cheapest) == 1 or weights[x] < weights[cheapest[1]]:
                cheapest.insert(1, x)
            del cheapest[2:]
    if len(cheapest) == 2:
        candidates.append(frozenset(cheapest))
    if not candidates:
        return None
    return min(candidates, key=lambda a: (sum(weights[x] for x in a), len(a)))


def minimum_cluster(
    left: Tree, right: Tree, weights: dict[frozenset[str], int] | None = None
) -> dict[str, Any] | None:
    taxa = left.support()
    if taxa != right.support():
        raise ValueError("The two trees must have exactly the same labelled leaves")
    weights = {x: 1 for x in taxa} if weights is None else weights
    if set(weights) != set(taxa) or any(
        type(w) is not int or w < 0 for w in weights.values()
    ):
        raise ValueError(
            "Weights must assign a nonnegative integer to every current leaf"
        )
    best = None
    left_parents, right_parents = parent_maps(left), parent_maps(right)
    for upath, p in left_parents:
        for vpath, q in right_parents:
            atoms = overlap_atoms(taxa, p, q)
            candidate = local_best(atoms, weights)
            if candidate is None:
                continue
            cost = sum(weights[x] for x in candidate)
            key = (cost, len(candidate))
            if best is None or key < best[0]:
                best = (
                    key,
                    candidate,
                    upath,
                    vpath,
                    sorted({p[x] for x in candidate}),
                    sorted({q[x] for x in candidate}),
                    atoms,
                )
    if best is None:
        return None
    key, candidate, upath, vpath, pc, qc, atoms = best
    return {
        "cluster": candidate,
        "weight": key[0],
        "size": len(candidate),
        "left_parent": upath,
        "right_parent": vpath,
        "left_children": pc,
        "right_children": qc,
        "safe_atoms": atoms,
    }


def restrict(tree: Tree, cluster: frozenset[frozenset[str]]) -> Tree | None:
    if tree.label is not None:
        return tree if tree.label in cluster else None
    kept = tuple(
        t for child in tree.children if (t := restrict(child, cluster)) is not None
    )
    if not kept:
        return None
    return kept[0] if len(kept) == 1 else Tree(children=kept)


def contract(tree: Tree, cluster: frozenset[frozenset[str]]) -> Tree:
    leaves = tree.support()
    if leaves == cluster:
        return Tree(label=frozenset(x for block in cluster for x in block))
    if not leaves.intersection(cluster) or tree.label is not None:
        return tree
    for i, child in enumerate(tree.children):
        if cluster <= child.support():
            new = list(tree.children)
            new[i] = contract(child, cluster)
            return Tree(children=tuple(new))
    selected, kept = [], []
    for child in tree.children:
        support = child.support()
        if support <= cluster:
            selected.append(child)
        elif support.isdisjoint(cluster):
            kept.append(child)
        else:
            raise ValueError("The supplied cluster is not a sibling union")
    if frozenset(x for child in selected for x in child.support()) != cluster:
        raise ValueError(
            "The selected child union does not equal the requested cluster"
        )
    kept.append(Tree(label=frozenset(x for block in cluster for x in block)))
    return kept[0] if len(kept) == 1 else Tree(children=tuple(kept))


def json_result(result: dict[str, Any] | None) -> dict[str, Any]:
    if result is None:
        return {"exists": False}
    out = dict(result)
    out["cluster"] = sorted(sorted(block) for block in result["cluster"])
    out["safe_atoms"] = sorted(
        sorted(sorted(block) for block in atom) for atom in result["safe_atoms"]
    )
    out["exists"] = True
    return out


def cluster_sequence(left: Tree, right: Tree) -> dict[str, Any]:
    steps = []
    while len(left.support()) >= 2:
        result = minimum_cluster(left, right)
        if result is None:
            raise AssertionError(
                "The full current taxon set is always a common cluster"
            )
        cluster = result["cluster"]
        step = json_result(result)
        lpart, rpart = restrict(left, cluster), restrict(right, cluster)
        assert lpart is not None and rpart is not None
        step["left_piece"] = lpart.external()
        step["right_piece"] = rpart.external()
        steps.append(step)
        left, right = contract(left, cluster), contract(right, cluster)
    return {
        "length_including_final_residual_pair": len(steps),
        "steps": steps,
        "remaining": left.external(),
        "selection_rule": "minimum cardinality of current leaves at every step",
    }


def solve(data: dict[str, Any], sequence: bool = False) -> dict[str, Any]:
    left, right = parse_tree(data["left"]), parse_tree(data["right"])
    if left.support() != right.support():
        raise ValueError("The input trees must use the same leaf labels")
    if sequence:
        if "weights" in data:
            raise ValueError(
                "Sequence mode uses current-leaf cardinality and accepts no weights"
            )
        return cluster_sequence(left, right)
    weights = None
    if "weights" in data:
        weights = {frozenset((x,)): w for x, w in data["weights"].items()}
    return json_result(minimum_cluster(left, right, weights))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--sequence", action="store_true")
    args = parser.parse_args()
    print(
        json.dumps(solve(json.loads(args.input.read_text()), args.sequence), indent=2)
    )


if __name__ == "__main__":
    main()
