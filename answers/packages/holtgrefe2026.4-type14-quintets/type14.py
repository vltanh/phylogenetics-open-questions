"""Exact unrooted displayed-tree distributions for the type-14 reversal family."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

BOTTOM = ("b1", "b2", "b3")
PARENT_SIDES = (("R1", "L"), ("R1", "L1"), ("R", "L1"))
SWITCHES = tuple(product((0, 1), repeat=3))


def switched_edges(top, switch):
    """Suppress the reticulation after choosing its single parent."""
    ports = [f"port_{a}" for a in top]
    spine = ["L", *ports, "R"]
    edges = list(zip(spine, spine[1:])) + [("L", "L1"), ("R", "R1")]
    edges.extend(zip(ports, top, strict=True))
    edges.extend((parents[bit], label)
                 for parents, bit, label in zip(PARENT_SIDES, switch, BOTTOM, strict=True))
    return edges


def split_signature(edges, taxa):
    """Repeated edges in a restricted split represent a suppressed subdivision."""
    neighbors = defaultdict(list)
    for a, b in edges:
        neighbors[a].append(b)
        neighbors[b].append(a)
    splits = set()
    for a, b in edges:
        component = {a}
        pending = [a]
        while pending:
            for u in neighbors[pending.pop()]:
                if u not in component and u != b:
                    pending.append(u)
                    component.add(u)
        part = component & taxa
        opposite = taxa - part
        if min(len(part), len(opposite)) >= 2:
            splits.add(min(tuple(sorted(part)), tuple(sorted(opposite))))
    return tuple(sorted(splits))


def signature(top, switch, taxa):
    return split_signature(switched_edges(top, switch), set(taxa))


def switch_mass(probabilities, switch):
    return prod(p if bit else 1 - p for p, bit in zip(probabilities, switch, strict=True))


def distribution(top, probabilities, taxa):
    result = defaultdict(Fraction)
    for switch in SWITCHES:
        result[signature(top, switch, taxa)] += switch_mass(probabilities, switch)
    return dict(result)


def restricted_family(top, probabilities, arity):
    labels = sorted((*top, *BOTTOM))
    return {taxa: distribution(top, probabilities, taxa)
            for taxa in combinations(labels, arity)}


def decode_quintet(a, b, masses):
    """Recover direction relative to the reference a-left, then physical p."""
    top = (a, b)
    taxa = top + BOTTOM
    expected = {signature(top,s,taxa) for s in SWITCHES}
    if set(masses) != expected or any(x <= 0 for x in masses.values()) or sum(masses.values()) != 1:
        raise ValueError("Expected a positive type-14 quintet law with total mass one")
    mixed = {s: masses[signature(top, s, taxa)] for s in SWITCHES if 0 < sum(s) < 3}
    logical_left = []
    for i in range(3):
        j = (i + 1) % 3
        single = tuple(int(k == j) for k in range(3))
        pair = tuple(int(k == i or k == j) for k in range(3))
        logical_left.append(mixed[pair] / (mixed[pair] + mixed[single]))
    plus = prod(logical_left)
    minus = prod(1 - x for x in logical_left)
    all_left = masses[signature(top, (1, 1, 1), taxa)]
    z = tuple(logical_left)
    if all_left == plus and distribution(top, z, taxa) == masses:
        return "ambiguous" if plus == minus else "reference", z
    q = tuple(1-x for x in z)
    if all_left == minus and distribution(top[::-1], q, taxa) == masses:
        return "reversed", q
    raise ValueError("The input law is incompatible with the exact type-14 model")


def sextet_witness(top, observation):
    """Identify the orientation by any all-one-side sextet topology."""
    if len(top) != 3:
        raise ValueError("A sextet witness needs exactly three top labels")
    taxa = tuple(top) + BOTTOM
    extremes = ((0, 0, 0), (1, 1, 1))
    if observation in {signature(top, bits, taxa) for bits in extremes}:
        return "reference"
    if observation in {signature(top[::-1], bits, taxa) for bits in extremes}:
        return "reversed"
    return "undecided"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("example", type=Path)
    args = parser.parse_args()
    data = json.loads(args.example.read_text())
    top = tuple(data["top"])
    probabilities = tuple(Fraction(value) for value in data["left_probabilities"])
    if len(top) < 2 or len(set(top + BOTTOM)) != len(top)+3:
        raise ValueError("Expected distinct labels with at least two top leaves")
    if set(top) & {"L","R","L1","R1"} or set(top) & {f"port_{a}" for a in top}:
        raise ValueError("Reserved switch vertex label")
    if len(probabilities) != 3 or not all(0 < x < 1 for x in probabilities):
        raise ValueError("Expected interior inheritance probabilities")
    compare = tuple(1 - x for x in probabilities)
    true_five = distribution(top, probabilities, (*top[:2], *BOTTOM))
    decoded, inheritance = decode_quintet(*top[:2], true_five)
    report = {"quintet_order": decoded, "inheritance_up_to_ambiguity": list(map(str, inheritance)),
              "equal_quintet_families_under_complement":
                  restricted_family(top, probabilities, 5) == restricted_family(top[::-1], compare, 5)}
    if len(top) >= 3:
        examined = top[:3]
        positive = prod(probabilities) + prod(compare)
        report["sextet_directional_witness_mass"] = str(positive)
        report["sextet_order_from_all_left"] = sextet_witness(
            examined, signature(examined, (1, 1, 1), examined + BOTTOM))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
