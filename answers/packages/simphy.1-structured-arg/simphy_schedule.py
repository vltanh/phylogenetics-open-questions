"""Convert a labeled SimPhy locus-tree export to a structured ancestry schedule."""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import isfinite
from pathlib import Path
import csv
import json
import re

from structured_arg import Demography


TOKEN = re.compile(r"'(?:[^']|'')*'|[^\s(),:;]+|[(),:;]")


@dataclass(frozen=True)
class Node:
    label: str
    length: float
    height: float
    children: tuple


def unquote(label):
    return label[1:-1].replace("''", "'") if label.startswith("'") else label


def locus_tree(text, tolerance=5e-7):
    tokens = TOKEN.findall(text)
    index = 0

    def take():
        nonlocal index
        if index >= len(tokens):
            raise ValueError("Unexpected end of locus tree")
        value = tokens[index]
        index += 1
        return value

    def next_is(value):
        return index < len(tokens) and tokens[index] == value

    def parse(root=False):
        if next_is("("):
            take()
            children = [parse()]
            while next_is(","):
                take()
                children.append(parse())
            if take() != ")" or len(children) != 2:
                raise ValueError("Expected a rooted binary SimPhy locus tree")
            heights = [child.height + child.length for child in children]
            if abs(heights[0] - heights[1]) > tolerance:
                raise ValueError("Locus tree is not ultrametric within the export rounding tolerance")
            height = sum(heights) / 2
        else:
            children = []
            height = 0.0
        if root:
            label = "__ancestral__"
            if not next_is(";"):
                raise ValueError("Expected an unlabeled SimPhy root without a stem length")
            length = 0.0
        else:
            label = unquote(take())
            if not label or label in {"(", ")", ",", ":", ";"}:
                raise ValueError("Use SimPhy's internal label option -OL 1")
            if take() != ":":
                raise ValueError("Expected a generation length for each locus edge")
            length = float(take())
            if not isfinite(length) or length <= 0:
                raise ValueError("Expected strictly positive locus edge durations")
        return Node(label, length, height, tuple(children))

    tree = parse(root=True)
    if take() != ";" or index != len(tokens):
        raise ValueError("Expected one plain Newick locus tree per export line")
    return tree


def convert(tree, daughter_roots, sites, individuals, pair_rate, recombination, contacts=()):
    """Use branch names from the exported locus tree in each migration contact."""
    children = {}
    leaves = []
    merger = {}

    def visit(node):
        if node.label in children:
            raise ValueError(f"Duplicate locus label {node.label}")
        children[node.label] = node
        if not node.children:
            leaves.append(node.label)
        else:
            for child in node.children:
                merger.setdefault(node.height, {})[child.label] = node.label
                visit(child)

    visit(tree)
    bounded = set(daughter_roots)
    if not bounded <= set(children) - {tree.label}:
        raise ValueError("The bounded daughter file names an unknown branch")
    if individuals < 1:
        raise ValueError("Give at least one individual per leaf")
    boundaries = set(merger)
    for first, second, start, end, rate in contacts:
        if first not in children or second not in children or first == second:
            raise ValueError("Use distinct labeled locus branches for each migration contact")
        if not 0.0 <= start < end <= tree.height or rate < 0:
            raise ValueError("Contact intervals must lie between sampling and the locus root")
        boundaries.update((start, end))
    active = set(leaves)
    epochs = []
    previous = 0.0
    contact_used = set()
    for time in sorted(boundaries - {0.0}):
        collapsing = merger.get(time, {})
        if not set(collapsing) <= active:
            raise ValueError("Inconsistent active branch set at an export row")
        middle = (previous + time) / 2
        migration = []
        for index, (first, second, start, end, rate) in enumerate(contacts):
            if start <= middle < end and {first, second} <= active:
                contact_used.add(index)
                migration.append([first, second, rate])
        epochs.append({"until": time, "coal": dict.fromkeys(sorted(active), pair_rate),
                       "migration": migration, "merge": collapsing,
                       "bounded": sorted(bounded & set(collapsing)),
                       "crossovers": [recombination] * (sites - 1)})
        active = {collapsing.get(branch, branch) for branch in active}
        previous = time
    if len(contact_used) != len(contacts):
        raise ValueError("A specified migration contact has no active overlap")
    assert active == {tree.label}
    epochs.append({"until": None, "coal": {tree.label: pair_rate},
                   "crossovers": [recombination] * (sites - 1)})
    samples = {f"{leaf}:{index + 1}": leaf for leaf in leaves for index in range(individuals)}
    data = {"positions": sites, "samples": samples, "epochs": epochs}
    Demography.load(data)
    return data


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("locus_trees", type=Path)
    parser.add_argument("bounded_daughters", type=Path)
    parser.add_argument("--locus", type=int, default=1)
    parser.add_argument("--sites", type=int, required=True)
    parser.add_argument("--individuals", type=int, default=1)
    parser.add_argument("--pair-rate", type=float, required=True)
    parser.add_argument("--recombination", type=float, default=0.0)
    parser.add_argument("--contact", nargs=5, action="append", default=[],
                        metavar=("SOURCE", "TARGET", "START", "END", "RATE"))
    args = parser.parse_args()
    try:
        if args.locus < 1:
            raise ValueError("Locus indices start at one")
        i = args.locus - 1
        tree = locus_tree(args.locus_trees.read_text().splitlines()[i])
        lines = args.bounded_daughters.read_text().splitlines()
        if len(lines) <= i:
            raise ValueError("The daughter file has no row for this locus")
        bounded = next(csv.reader([lines[i]], quotechar="'"))
        contacts = [(first, second, float(start), float(end), float(rate))
                    for first, second, start, end, rate in args.contact]
        data = convert(tree, bounded, args.sites, args.individuals, args.pair_rate, args.recombination, contacts)
    except (OSError, ValueError, IndexError) as exc:
        parser.error(str(exc))
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
