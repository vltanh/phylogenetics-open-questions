"""Exact revision of a finite, fixed-guide catalogue of restriction profiles."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True)
class Candidate:
    """A topology, its restrictions, event evidence and attained score.

    An event is a pair (identifier, positions). A matching record at a listed
    position supplies evidence for this event. Use a joint admissibility
    predicate when event attribution requires a simultaneous assignment.
    """

    key: object
    records: tuple
    events: tuple = ()
    score: Fraction = Fraction(0)


@dataclass(frozen=True)
class Revision:
    candidate: Candidate
    retained: frozenset
    changed: frozenset
    erased: frozenset
    cost: Fraction

    @property
    def repaired(self):
        return self.candidate.records


def _indices(positions, universe):
    positions = frozenset(positions)
    if not positions <= universe:
        raise ValueError("positions must index the scheduled records")
    return positions


def _prepare(candidates, weights):
    candidates = tuple(candidates)
    if not candidates:
        raise ValueError("supply a nonempty catalogue for a single guide")
    n = len(candidates[0].records)
    universe = frozenset(range(n))
    weight = (Fraction(1),) * n if weights is None else tuple(map(Fraction, weights))
    if len(weight) != n or any(x < 0 for x in weight):
        raise ValueError("use a nonnegative weight per index")
    names = set()
    for c in candidates:
        if c.key in names:
            raise ValueError("candidate keys must be distinct")
        names.add(c.key)
        if len(c.records) != n or any(v is None for v in c.records):
            raise ValueError("supply every restriction of each candidate")
        Fraction(c.score)
        if not isinstance(c.events, tuple):
            raise TypeError("event evidence must be a tuple")
        events = set()
        for event, positions in c.events:
            if event in events:
                raise ValueError("a candidate represents a repeated event")
            events.add(event)
            if not isinstance(positions, (set, frozenset)):
                raise TypeError("event support positions must be sets")
            _indices(positions, universe)
    return candidates, weight, universe


def _mass(weight, positions):
    return sum((weight[i] for i in positions), Fraction(0))


def _feasible(candidate, retained, joint):
    return all(retained & positions for _, positions in candidate.events) and (
        joint is None or joint(candidate, retained)
    )


def merge(candidates, observed, weights=None, joint=None):
    """Return all optimum revisions, or () if no candidate has provenance.

    None denotes an erasure. The optional joint(candidate, retained) predicate
    must be upward closed in retained. The catalogue fixes the guide, valid
    topologies, event identities and scores. Ties in retained weight are
    resolved by maximum score across all retained sets.
    """
    candidates, weight, universe = _prepare(candidates, weights)
    observed = tuple(observed)
    if len(observed) != len(weight):
        raise ValueError("each position needs a record or an erasure")
    erased = frozenset(i for i, value in enumerate(observed) if value is None)
    active = universe - erased
    best = None
    winners = []
    for candidate in candidates:
        kept = frozenset(i for i in active if observed[i] == candidate.records[i])
        if not _feasible(candidate, kept, joint):
            continue
        changed = active - kept
        cost = _mass(weight, changed)
        objective = cost, -Fraction(candidate.score)
        if best is None or objective < best:
            best = objective
            winners.clear()
        if objective == best:
            winners.append(Revision(candidate, kept, changed, erased, cost))
    return tuple(winners)


def _subsets(items):
    items = sorted(items)
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def _partition(weight, positions):
    """An exact light side as an attainable sum at most half the total."""
    total = _mass(weight, positions)
    states = {Fraction(0): frozenset()}
    for i in sorted(positions):
        for cost, chosen in tuple(states.items()):
            target = cost + weight[i]
            if 2 * target <= total:
                states.setdefault(target, chosen | {i})
    half = max(states)
    return total - half, states[half]


@dataclass(frozen=True)
class Attack:
    """A provenance deletion or an indistinguishable pair at the first bad budget."""

    cost: Fraction
    first: Candidate
    changed: frozenset
    erased: frozenset
    other: Candidate | None = None

    def profile(self, alternate=None):
        """Form the received profile. For deletion supply alternate(index, record)."""
        received = list(self.first.records)
        for i in self.erased:
            received[i] = None
        for i in self.changed:
            if self.other is not None:
                replacement = self.other.records[i]
            elif alternate is not None:
                replacement = alternate(i, received[i])
            else:
                raise ValueError("provide a legal alternative at each attacked position")
            if replacement is None or replacement == received[i]:
                raise ValueError("replacement must change the record without erasing it")
            received[i] = replacement
        return tuple(received)


def first_failure(candidates, weights=None, erased=(), forced=(), joint=None):
    """Find the sharp uniform failure budget and exhibit an attack.

    At a forced position exactly one legal observation exists. At every
    other position an alternative to each truth must be legal. Return None
    when no permissible finite budget can cause failure. Use the same
    catalogue and monotone joint predicate as in merge.
    """
    candidates, weight, universe = _prepare(candidates, weights)
    erased = _indices(erased, universe)
    forced = _indices(forced, universe)
    active = universe - erased
    if any(c.records[i] != candidates[0].records[i] for c in candidates for i in forced):
        raise ValueError("all candidates must agree at forced positions")

    def attacks():
        for c in candidates:
            for _, support in c.events:
                if not (active & forced & support):
                    deletion = active & support
                    yield Attack(_mass(weight, deletion), c, deletion, erased)
            if joint is not None:
                for deletion in _subsets(active - forced):
                    if not joint(c, active - deletion):
                        yield Attack(_mass(weight, deletion), c, deletion, erased)
        for a, b in combinations(candidates, 2):
            differ = {i for i in active if a.records[i] != b.records[i]}
            amount, side = _partition(weight, differ)
            yield Attack(amount, a, side, erased, b)

    return min(attacks(), key=lambda attack: attack.cost, default=None)
