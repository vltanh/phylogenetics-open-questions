"""Exact Towering distances for the protected mobile-leaf modules."""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
import json


@dataclass(frozen=True)
class Module:
    left_edge: Q
    right_edge: Q
    start_tip: Q
    end_tip: Q
    separator: Q
    end_left_edge: Q | None = None
    end_right_edge: Q | None = None

    @property
    def target_left(self):
        return self.left_edge if self.end_left_edge is None else self.end_left_edge

    @property
    def target_right(self):
        return self.right_edge if self.end_right_edge is None else self.end_right_edge

    @property
    def keep_squared(self):
        a, b, p, q = self.left_edge, self.right_edge, self.start_tip, self.end_tip
        return (a + self.target_right)**2 + self.target_left**2 + b*b + (p - q)**2

    @property
    def drop_squared(self):
        return ((self.start_tip + self.end_tip)**2 + (self.left_edge - self.target_left)**2
                + (self.right_edge - self.target_right)**2)

    @property
    def drop(self):
        return self.drop_squared < self.keep_squared

    def event(self, drop=None):
        if drop is None:
            drop = self.drop
        a, b = ((self.start_tip, self.end_tip) if drop
                else (self.left_edge, self.target_right))
        return a / (a + b)


def parse(data):
    anchors = Q(data["anchor_pendant"])
    fields = ("left_edge", "right_edge", "start_tip", "end_tip", "separator")
    optional = ("end_left_edge", "end_right_edge")
    modules = [Module(*(Q(row[field]) for field in fields),
                      *(Q(row[f]) if f in row else None for f in optional))
               for row in data["modules"]]
    if len(modules) < 2:
        raise ValueError("Provide at least two modules")
    if anchors <= 0 or any(Q(row[field]) <= 0 for row in data["modules"]
                          for field in fields + optional if field in row):
        raise ValueError("The exact template uses positive lengths")
    return anchors, modules


def solve(anchors, modules):
    squares = [min(block.drop_squared, block.keep_squared) for block in modules]
    total = sum(squares)
    if any(4 * length**2 <= total for length in [anchors, *(m.separator for m in modules)]):
        raise ValueError("The separator and pendant certificate requires twice each length > distance")
    events = sorted((m.event(), i, m.drop) for i, m in enumerate(modules))
    return total, events


def split_state(anchors, modules, time, *, before=False, modes=None):
    """A split-length vector immediately before or after zero-cost jumps at time."""
    if modes is None:
        modes = [m.drop for m in modules]
    vector = {frozenset({"anchor"}): anchors}

    def add(split, length):
        if length > 0:
            vector[frozenset(split)] = length

    for i, (m, drop) in enumerate(zip(modules, modes, strict=True)):
        a, b, p, q = m.left_edge, m.right_edge, m.start_tip, m.end_tip
        target_a, target_b = m.target_left, m.target_right
        A = {f"{i}:a1", f"{i}:a2"}
        B = {f"{i}:b1", f"{i}:b2"}
        C, x = f"{i}:c", f"{i}:x"
        for leaf in A | B | {C}:
            add({leaf}, anchors)
        add(A | B | {C, x}, m.separator)
        if drop:
            signed = p - (p + q) * time
            left_attachment = signed > 0 or (signed == 0 and before)
            add(A | ({x} if left_attachment else set()), a * (1 - time) + target_a * time)
            add(B | (set() if left_attachment else {x}), b * (1 - time) + target_b * time)
            add({x}, abs(signed))
        else:
            signed = a - (a + target_b) * time
            add(A, target_a * time)
            add(B, b * (1 - time))
            add(A | {x}, signed)
            add(B | {x}, -signed)
            add({x}, p * (1 - time) + q * time)
    return vector


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file with protected pendant and module lengths")
    args = parser.parse_args()
    with open(args.input, encoding="utf-8") as stream:
        anchors, modules = parse(json.load(stream))
    total, events = solve(anchors, modules)
    print(json.dumps({
        "distance_squared": str(total),
        "events": [{"module": i, "time": str(time), "event": "prune-and-regraft" if drop
                    else "switch-incompatible-splits"} for time, i, drop in events],
    }))


if __name__ == "__main__":
    main()
