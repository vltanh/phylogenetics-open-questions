"""Four-slot distance-one tail moves on fully labelled planted binary networks."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True, order=True)
class Move:
    moving: tuple
    target: tuple


class Network:
    def __init__(self, arcs, *, verify=True):
        raw = tuple(arcs)
        self.arcs = frozenset(raw)
        self.parents = {}
        self.children = {}
        for u, v in raw:
            self.children.setdefault(u, set()).add(v)
            self.children.setdefault(v, set())
            self.parents.setdefault(u, set())
            self.parents.setdefault(v, set()).add(u)
        if verify:
            if len(raw) != len(self.arcs):
                raise ValueError("Parallel arcs")
            roles = [(len(self.parents[v]), len(self.children[v])) for v in self.parents]
            if roles.count((0, 1)) != 1 or any(d not in {(0, 1), (1, 0), (1, 2), (2, 1)}
                                                   for d in roles):
                raise ValueError("Expected planted binary network degrees")
            if not self.is_dag():
                raise ValueError("Directed cycle")

    def is_dag(self):
        remaining = {v: len(p) for v, p in self.parents.items()}
        ready = deque(v for v, n in remaining.items() if n == 0)
        count = 0
        while ready:
            u = ready.popleft()
            count += 1
            for v in self.children[u]:
                remaining[v] -= 1
                if remaining[v] == 0:
                    ready.append(v)
        return count == len(remaining)

    def pruning(self, moving):
        u, v = moving
        if (moving not in self.arcs or len(self.parents[u]) != 1
                or len(self.children[u]) != 2):
            return None
        parent, = self.parents[u]
        child, = self.children[u] - {v}
        return parent, child

    def incident(self, v):
        return {(p, v) for p in self.parents[v]} | {(v, c) for c in self.children[v]}

    def slots(self, moving):
        """Four candidate codes. A triangle target is rejected in both slots."""
        pruning = self.pruning(moving)
        if pruning is None:
            return (None,) * 4
        p, c = pruning
        u, _ = moving
        up = sorted(self.incident(p) - {(p, u)})
        down = sorted(self.incident(c) - {(u, c)})
        result = []
        for side in (up, down):
            result.extend(Move(moving, f) if f != (p, c) else None for f in side)
            result.extend([None] * (2 - len(side)))
        return tuple(result)

    def apply(self, move):
        """Apply an encoded off-diagonal move, or return None for rejection."""
        if move is None or move not in self.slots(move.moving):
            return None
        p, c = self.pruning(move.moving)
        u, _ = move.moving
        a, b = move.target
        remaining = self.arcs - {(p, u), (u, c), move.target}
        added = {(p, c), (a, u), (u, b)}
        if len(added) != 3 or remaining & added:
            return None
        candidate = Network(remaining | added, verify=False)
        if not candidate.is_dag():
            return None
        return candidate

    def reverse(self, move):
        return Move(move.moving, self.pruning(move.moving))

    def proposals(self):
        for e in sorted(self.arcs):
            for move in self.slots(e):
                after = self.apply(move)
                if after is not None:
                    yield move, after

    def descriptors_to(self, after):
        """Enumerate bounded candidates from the removed arcs of an outcome."""
        deleted = self.arcs - after.arcs
        added = after.arcs - self.arcs
        if len(deleted) != len(added) or len(deleted) not in (2, 3):
            return ()
        endpoints = {u for edge in deleted for u in edge}
        result = []
        for u in sorted(endpoints):
            if u not in self.children:
                continue
            for v in sorted(self.children[u]):
                for move in self.slots((u, v)):
                    if move is None:
                        continue
                    p, c = self.pruning(move.moving)
                    a, b = move.target
                    removed = {(p, u), (u, c), move.target}
                    inserted = {(p, c), (a, u), (u, b)}
                    new = inserted - removed
                    if (len(inserted) == 3 and not new & self.arcs
                            and deleted == removed - inserted and added == new):
                        result.append(move)
        return tuple(result)

    def transition_mass(self, after):
        if self.arcs == after.arcs:
            return 1 - Fraction(sum(1 for _ in self.proposals()), 4 * len(self.arcs))
        return Fraction(len(self.descriptors_to(after)), 4 * len(self.arcs))
