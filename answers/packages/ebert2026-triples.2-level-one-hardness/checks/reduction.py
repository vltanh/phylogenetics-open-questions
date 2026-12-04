"""Exact reductions from positive NAE-3SAT to LCA triple consistency."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import combinations
import json


def triple(x, y, z):
    return min(x, y), max(x, y), z


def sorted_triples(x, y, z):
    return (triple(x, y, z), triple(x, z, y), triple(y, z, x))


def boolean_constraints(n, clauses):
    variables = range(1, n + 1)
    if any(not len(c) == len(set(c)) == 3 or any(i not in variables for i in c)
           for c in clauses):
        raise ValueError("Clauses must have three distinct positive variables in [1,n]")
    inversions = [(i, -i, bit) for i in variables for bit in ("zero", "one")]
    return inversions + [(x, y, -z) for x, y, z in clauses]


def truth(ref, assignment):
    if ref == "zero":
        return False
    if ref == "one":
        return True
    value = assignment[abs(ref) - 1]
    return value if ref > 0 else not value


def boolean_relation(x, y, z):
    return x != y or y == z


@dataclass
class Instance:
    style: str
    degree: int
    labels: tuple
    required: set
    forbidden: set
    masters: dict
    occurrence_tips: list
    constraints: list

    def json_data(self):
        return {"leaves": self.labels, "required": sorted(self.required),
                "forbidden": sorted(self.forbidden)}


def build_instance(n, clauses, style="level-one", degree=2):
    if n < 1 or degree < 2 or style not in ("level-one", "tree"):
        raise ValueError("Use n≥1, degree≥2, and a supported construction")
    constraints = boolean_constraints(n, clauses)
    first = 4 if style == "level-one" else degree
    keys = tuple(range(1, n + 1)) + tuple(range(-n, 0))
    masters = {ref: i for i, ref in enumerate(keys, start=first)}
    next_tip = first + len(masters)
    occurrences = [tuple(range(next_tip + 3 * i, next_tip + 3 * i + 3))
                   for i in range(len(constraints))]
    labels = tuple(range(next_tip + 3 * len(occurrences)))
    forbidden, required = set(), set()
    a, b = 0, 1
    if style == "level-one":
        d, s = 2, 3
        required.update((triple(s, a, b), triple(a, d, s)))
        forbidden.update(sorted_triples(a, b, d))
        for x in labels[first:]:
            forbidden.update((triple(a, b, x), triple(a, d, x), triple(b, d, x),
                              triple(d, x, a)))
    else:
        for i, j in combinations(range(degree), 2):
            forbidden.update(triple(i, j, x) for x in labels if x not in (i, j))
        for d in range(2, degree):
            forbidden.update(triple(d, x, a) for x in labels[first:])
    for source, (x, y, z) in zip(constraints, occurrences, strict=True):
        forbidden.add(triple(x, y, z))
        for ref, label in zip(source, (x, y, z), strict=True):
            if ref == "zero":
                forbidden.add(triple(b, label, a))
            elif ref == "one":
                forbidden.add(triple(a, label, b))
            else:
                master = masters[ref]
                forbidden.update((triple(a, label, master), triple(b, label, master)))
    return Instance(style, degree, labels, required, forbidden, masters, occurrences, constraints)


class Builder:
    def __init__(self):
        self.next_internal = -1
        self.children = {}

    def parent(self, *children):
        result = self.next_internal
        self.next_internal -= 1
        self.children[result] = children
        return result

    def join(self, members):
        root = members[-1]
        for member in reversed(members[:-1]):
            root = self.parent(member, root)
        return root


class Network:
    def __init__(self, root, children):
        self.root = root
        self.children = children
        self.parents = {}
        self._ancestor_sets = {}
        self._pair_lcas = {}
        for u, child_list in children.items():
            self.parents.setdefault(u, [])
            for v in child_list:
                self.parents.setdefault(v, []).append(u)

    def ancestors(self, v):
        if v not in self._ancestor_sets:
            self._ancestor_sets[v] = frozenset({v}).union(
                *(self.ancestors(u) for u in self.parents[v])
            )
        return self._ancestor_sets[v]

    def lca(self, x, y):
        key = min(x, y), max(x, y)
        if key not in self._pair_lcas:
            common = self.ancestors(x) & self.ancestors(y)
            least = [u for u in common if not any(u in self.ancestors(v) for v in common - {u})]
            self._pair_lcas[key] = least[0] if len(least) == 1 else None
        return self._pair_lcas[key]

    def displays(self, x, y, z):
        xy, xz, yz = self.lca(x, y), self.lca(x, z), self.lca(y, z)
        return xy is not None and xz is not None and xz == yz and xy != xz and (
            xz in self.ancestors(xy)
        )

    def agreeing(self, instance):
        return all(self.displays(*r) for r in instance.required) and all(
            not self.displays(*f) for f in instance.forbidden
        )

    def json_data(self):
        return {"root": self.root, "arcs": [(u, v) for u, children in self.children.items()
                                          for v in children]}


def construct_witness(instance, assignment):
    if not all(boolean_relation(*(truth(ref, assignment) for ref in source))
               for source in instance.constraints):
        raise ValueError("The supplied assignment violates a NAE clause")
    builder = Builder()
    parts = [[], []]
    for ref, master in instance.masters.items():
        parts[truth(ref, assignment)].append(master)
    for constraint, tips in zip(instance.constraints, instance.occurrence_tips, strict=True):
        groups = [[x for ref, x in zip(constraint, tips, strict=True)
                   if truth(ref, assignment) == color] for color in (0, 1)]
        for color, group in enumerate(groups):
            if len(group) == 3:
                x, y, z = group
                parts[color].append(builder.parent(y, builder.parent(x, z)))
            elif group:
                parts[color].append(builder.join(group))
    side = [builder.parent(color, builder.join(group)) if group else color
            for color, group in enumerate(parts)]
    if instance.style == "tree":
        root = builder.parent(*side, *range(2, instance.degree))
    else:
        retic = builder.parent(2)
        pa = builder.parent(side[0], retic)
        pb = builder.parent(side[1], retic)
        root = builder.parent(builder.parent(3, pa), pb)
    return Network(root, builder.children)


def decode_master_colors(instance, network):
    a, b = 0, 1
    root = network.lca(a, b)
    result = {}
    for ref, leaf in instance.masters.items():
        with_a, with_b = network.lca(a, leaf), network.lca(b, leaf)
        on_a = with_a is not None and with_a != root and root in network.ancestors(with_a)
        on_b = with_b is not None and with_b != root and root in network.ancestors(with_b)
        if on_a == on_b:
            raise ValueError("The master leaf is outside the two truth branches")
        result[ref] = on_b
    return result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("variables", type=int)
    parser.add_argument("clauses", help="JSON list of positive NAE triples")
    parser.add_argument("--style", choices=("level-one", "tree"), default="level-one")
    parser.add_argument("--degree", type=int, default=2)
    parser.add_argument("--assignment", help="Optional JSON Boolean assignment for a witness")
    args = parser.parse_args()
    instance = build_instance(args.variables, json.loads(args.clauses), args.style, args.degree)
    result = instance.json_data()
    if args.assignment is not None:
        assignment = json.loads(args.assignment)
        if len(assignment) != args.variables or any(x not in (0, 1) for x in assignment):
            parser.error("provide one Boolean value per original variable")
        result["witness"] = construct_witness(instance, assignment).json_data()
    print(json.dumps(result))


if __name__ == "__main__":
    main()
