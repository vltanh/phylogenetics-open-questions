"""Construct compatible histories in a common-clock cell of dated gene-tree data."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, prod

from genes import partitions
from tape import coordinate


def cells(network, n, epochs):
    """All strict orderings of internal vertices interleaved with dated sample events."""
    root = len(network.rows)
    if not 0 < n <= root+1 or not epochs:
        raise ValueError("invalid number of populations or epochs")
    children = {p: set() for p in range(n, root+1)}
    for i, row in enumerate(network.rows):
        if i < n and row.second is not None:
            raise ValueError("tips must have unique parents")
        for arc in (row.first, row.second):
            if arc:
                if arc.parent < n:
                    raise ValueError("a tip cannot receive child populations")
                if i >= n:
                    children[arc.parent].add(i)

    def extend(order):
        if len(order) == len(children):
            for slots in combinations_with_replacement(range(epochs), len(order)):
                yield tuple(tuple(i for i, p in zip(order, slots) if p == e)
                            for e in range(epochs))
            return
        for i in children:
            if i not in order and children[i].issubset(order):
                yield from extend(order + (i,))

    yield from extend(())


@dataclass(frozen=True)
class History:
    hazard: tuple
    choices: tuple

    def score(self, tape, z):
        if len(z) != len(self.hazard):
            raise ValueError("expected a transformed duration for each slot")
        value = tape.constant(prod(coordinate(u)**a for a, u in zip(self.hazard, z)))
        for label, left in self.choices:
            value = tape.mul(value, tape.draw(label, int(left), int(not left)))
        return value


def histories(network, n, origins, cell, events):
    """Events are None or pairs of current descendant masks at consecutive fixed dates."""
    if len(cell) != len(events) or not origins or not all(0 <= i < n for i in origins):
        raise ValueError("check the epoch count and sampling populations")
    if not events or not 1 <= n <= len(network.rows):
        raise ValueError("expected a dated observation on terminal populations")
    order = tuple(range(n)) + tuple(i for epoch in cell for i in epoch)
    if sorted(order) != list(range(len(network.rows)+1)):
        raise ValueError("each internal vertex must occur once in the order")
    rank = {i: j for j, i in enumerate(order)}
    for i, row in enumerate(network.rows):
        if i < n and row.second:
            raise ValueError("tips must have unique parents")
        for arc in (row.first, row.second):
            if arc and (arc.parent < n or rank[i] >= rank[arc.parent]):
                raise ValueError("cell violates the network order")
    leaves = {1 << i for i in range(len(origins))}
    for pair in events:
        if pair is not None:
            a, b = pair
            if a == b or a not in leaves or b not in leaves:
                raise ValueError("event does not merge two current clades")
            leaves -= {a, b}
            leaves.add(a | b)
    if len(leaves) != 1:
        raise ValueError("a dated tree must be complete")
    start = {}
    for j, i in enumerate(origins):
        arc = (i, network.rows[i].first.parent)
        start[arc] = start.get(arc, ()) + (1 << j,)
    states = [(start, (), ())]
    for vertices, pair in zip(cell, events):
        for event in vertices+(None,):
            new = []
            for active, rates, draws in states:
                clock = rates+(sum(comb(len(F), 2) for F in active.values()),)
                if event is None:
                    if pair is None:
                        new.append((active, clock, draws))
                    else:
                        a, b = pair
                        for arc, F in active.items():
                            if a in F and b in F:
                                G = tuple(i for i in F if i not in pair)+(a | b,)
                                new.append((active | {arc: G}, clock, draws))
                    continue
                F = tuple(i for (_, p), H in active.items() if p == event for i in H)
                remaining = {k: f for k, f in active.items() if k[1] != event}
                row = network.rows[event] if event < len(network.rows) else None
                if not row or not row.second:
                    p = row.first.parent if row else None
                    remaining[event, p] = F
                    new.append((remaining, clock, draws))
                else:
                    for L, R in partitions(F):
                        destinations = {(event, row.first.parent): L, (event, row.second.parent): R}
                        choices = ((row.gamma, True),)*len(L) + ((row.gamma, False),)*len(R)
                        new.append((remaining | destinations, clock, draws+choices))
            states = new
    return [History(h, c) for _, h, c in states]

def corners(cell, lengths):
    """The supplied lengths are exp(-epoch length). A corner puts a full epoch in one slot."""
    if len(cell) != len(lengths) or not all(0 < coordinate(z) < 1 for z in lengths):
        raise ValueError("expected positive durations for the epochs")
    sizes = [len(v)+1 for v in cell]
    for indexes in product(*(range(k) for k in sizes)):
        yield tuple(Q(z) if i == chosen else Q(1)
                    for k, chosen, z in zip(sizes, indexes, lengths) for i in range(k))


def fit_orders(tape, network, n, data, lengths):
    """Compile each order's limiting corner outputs, including within-locus averaging."""
    scores = {}
    for cell in cells(network, n, len(lengths)):
        terms = []
        viable = True
        for origins, alternatives in data:
            if not alternatives:
                raise ValueError("expected a gene tree in every locus")
            pool = [h for events in alternatives
                    for h in histories(network, n, origins, cell, events)]
            if not pool:
                viable = False
                break
            terms.append((pool, len(alternatives)))
        if viable:
            for z in corners(cell, lengths):
                scores[cell, z] = tape.joint(tape.average(
                    (h.score(tape, z) for h in pool), ntrees) for pool, ntrees in terms)
    return scores
