"""Unrooted binary trees represented by both sides of every edge split."""
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Tree:
    leaves: frozenset
    sides: frozenset

    def restrict(self, labels):
        labels = frozenset(labels)
        assert labels and labels <= self.leaves
        return Tree(labels, frozenset(c for s in self.sides
                                      if (c := s & labels) and c != labels))

    def edges(self):
        x = min(self.leaves)
        return (s for s in self.sides if x not in s)

    def cherries(self):
        return (s for s in self.sides if len(s) == 2)

    def arms(self, cherry):
        off = self.leaves - cherry
        candidates = [s for s in self.sides if s <= off]
        return tuple(s for s in candidates if not any(s < t for t in candidates))

    def overlap(self, blocks):
        for i, j in combinations(range(len(blocks)), 2):
            for e in self.edges():
                if spans(blocks[i], e) and spans(blocks[j], e):
                    return i, j, e
        return None


def spans(labels, edge):
    return bool(labels & edge and labels - edge)


def parse(expression):
    """Suppress the top of a parenthesized binary tree on distinct integer labels."""
    parts, seen = set(), set()

    def walk(t):
        if type(t) is int:
            if t in seen:
                raise ValueError("Duplicate leaf")
            seen.add(t)
            s = frozenset([t])
        else:
            left, right = t
            s = walk(left) | walk(right)
        parts.add(s)
        return s

    leaves = walk(expression)
    parts.remove(leaves)
    return Tree(leaves, frozenset(parts | {leaves - s for s in parts}))
