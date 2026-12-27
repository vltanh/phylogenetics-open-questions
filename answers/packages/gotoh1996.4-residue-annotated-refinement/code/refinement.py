"""Exact singleton refinement of a fixed, projected-pair alignment score."""

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


Number = int | Fraction
CoordinateScore = Callable[[int, int], Number]
GapTerms = Callable[[int, int], tuple[Number, Number]]
State = tuple[int, int]
Candidate = tuple[Number, int]
DIAGONAL, QUERY = 0, 1


@dataclass(frozen=True)
class PairTerms:
    """Costs use the two consumed-residue counts immediately after the event.

    A gap callback returns (opening, extension). The match callback returns
    a similarity. Keep all terms fixed across the refinement.
    """

    match: CoordinateScore
    profile_only: GapTerms
    query_only: GapTerms
    weight: Number = 1

    def reversed(self) -> "PairTerms":
        return PairTerms(
            lambda p, q: self.match(q, p),
            lambda p, q: self.query_only(q, p),
            lambda p, q: self.profile_only(q, p),
            self.weight,
        )


class RangeMaximum:
    """Range addition and argmax on active entries; intervals are inclusive."""

    def __init__(self, length: int):
        size = 1 << (length - 1).bit_length()
        self.size = size
        self.best: list[Candidate | None] = [None] * (2 * size)
        self.lazy: list[Number] = [0] * (2 * size)

    def _add(self, node: int, delta: Number) -> None:
        value = self.best[node]
        if value is not None:
            self.best[node] = (value[0] + delta, value[1])
            self.lazy[node] += delta

    def _push(self, node: int) -> None:
        delta = self.lazy[node]
        if delta:
            self._add(2 * node, delta)
            self._add(2 * node + 1, delta)
            self.lazy[node] = 0

    def _pull(self, node: int) -> None:
        left, right = self.best[2 * node:2 * node + 2]
        self.best[node] = max(left, right) if left is not None and right is not None else left or right

    def _install(self, node: int, start: int, end: int, index: int, score: Number) -> None:
        if start == end:
            self.best[node] = (score, index)
            self.lazy[node] = 0
            return
        self._push(node)
        middle = (start + end) // 2
        if index <= middle:
            self._install(2 * node, start, middle, index, score)
        else:
            self._install(2 * node + 1, middle + 1, end, index, score)
        self._pull(node)

    def install(self, index: int, score: Number | None) -> None:
        if score is not None:
            self._install(1, 0, self.size - 1, index, score)

    def _range_add(
        self, node: int, start: int, end: int, low: int, high: int, delta: Number
    ) -> None:
        if low <= start and end <= high:
            self._add(node, delta)
            return
        self._push(node)
        middle = (start + end) // 2
        if low <= middle:
            self._range_add(2 * node, start, middle, low, high, delta)
        if middle < high:
            self._range_add(2 * node + 1, middle + 1, end, low, high, delta)
        self._pull(node)

    def add(self, low: int, high: int, delta: Number) -> None:
        if low <= high and delta:
            self._range_add(1, 0, self.size - 1, low, high, delta)

    @property
    def maximum(self) -> Candidate | None:
        return self.best[1]


def _occupancy(profile: Sequence[str]) -> tuple[list[list[int]], list[list[int]]]:
    counts = []
    occupied = []
    for row in profile:
        prefix, last = [0], [0]
        for col, symbol in enumerate(row, start=1):
            prefix.append(prefix[-1] + (symbol != "-"))
            last.append(col if symbol != "-" else last[-1])
        counts.append(prefix)
        occupied.append(last)
    return counts, occupied


def _best(trees: tuple[RangeMaximum, RangeMaximum]) -> tuple[Number, int, int] | None:
    candidates = [
        (value[0], value[1], mode)
        for mode, tree in enumerate(trees)
        if (value := tree.maximum) is not None
    ]
    return max(candidates, default=None)


def _try_query_step(
    i: int,
    j: int,
    diagonal: bool,
    scores: Sequence[PairTerms],
    counts: list[list[int]],
    occupied: list[list[int]],
    trees: tuple[RangeMaximum, RangeMaximum],
) -> tuple[Number, int, int] | None:
    common: Number = 0
    charges = []
    for row, terms in enumerate(scores):
        if diagonal and occupied[row][i + 1] == i + 1:
            common += terms.weight * terms.match(counts[row][i + 1], j)
            continue
        opening, extension = terms.query_only(counts[row][i], j)
        common -= terms.weight * extension
        opening *= terms.weight
        last = occupied[row][i]
        charges.append((last, opening))
        for tree in trees:
            tree.add(0, last - 1, -opening)
        trees[DIAGONAL].add(last, last, -opening)
    result = _best(trees)
    for last, opening in charges:
        for tree in trees:
            tree.add(0, last - 1, opening)
        trees[DIAGONAL].add(last, last, opening)
    if result is None:
        return None
    score, previous_column, previous_mode = result
    return score + common, previous_column, previous_mode


def _check_alignment(rows: Sequence[str]) -> int:
    width = len(rows[0]) if rows else 0
    if any(len(row) != width for row in rows):
        raise ValueError("all rows must have the same width")
    if any(all(row[i] == "-" for row in rows) for i in range(width)):
        raise ValueError("the alignment must have no all-gap column")
    return width


def realign(
    profile: Sequence[str], query: str, scores: Sequence[PairTerms]
) -> tuple[Number, str]:
    """Maximize cross-pair score and return a path of P, Q, and D moves."""
    width = _check_alignment(profile)
    if "-" in query:
        raise ValueError("query must be an ungapped sequence")
    if len(profile) != len(scores):
        raise ValueError("supply one pair model for each profile row")

    counts, occupied = _occupancy(profile)
    previous: list[list[Number | None]] = [[None] * (width + 1) for _ in range(2)]
    previous[DIAGONAL][0] = 0
    traceback: list[list[list[State | None]]] = []
    for j in range(len(query) + 1):
        trees = (RangeMaximum(width + 1), RangeMaximum(width + 1))
        next_scores: list[list[Number | None]] = [[None] * (width + 1) for _ in range(2)]
        predecessor: list[list[State | None]] = [[None] * (width + 1) for _ in range(2)]
        for i in range(width + 1):
            if i:
                for row, terms in enumerate(scores):
                    if occupied[row][i] == i:
                        opening, extension = terms.profile_only(counts[row][i], j)
                        for tree in trees:
                            tree.add(0, i - 1, -terms.weight * extension)
                            tree.add(occupied[row][i - 1], i - 1, -terms.weight * opening)
            for mode, tree in enumerate(trees):
                tree.install(i, previous[mode][i])
            if j < len(query):
                for mode, target in ((QUERY, i), (DIAGONAL, i + 1)):
                    if target > width:
                        continue
                    trial = _try_query_step(i, j + 1, mode == DIAGONAL, scores, counts, occupied, trees)
                    if trial is not None:
                        score, previous_column, previous_mode = trial
                        next_scores[mode][target] = score
                        predecessor[mode][target] = (previous_column, previous_mode)
        if j < len(query):
            previous = next_scores
            traceback.append(predecessor)

    best = _best(trees)
    assert best is not None
    score, column, mode = best
    reverse_path = ["P" * (width - column)]
    for predecessor in reversed(traceback):
        prior = predecessor[mode][column]
        assert prior is not None
        prior_column, prior_mode = prior
        reverse_path.append("D" if mode == DIAGONAL else "Q")
        reverse_path.append("P" * (column - (mode == DIAGONAL) - prior_column))
        column, mode = prior_column, prior_mode
    return score, "".join(reversed(reverse_path))


def pair_score(first: str, second: str, terms: PairTerms) -> Number:
    """Score two equal-width alignment rows after suppressing double gaps."""
    p = q = 0
    last = ""
    total: Number = 0
    for a, b in zip(first, second, strict=True):
        if a == "-" and b == "-":
            continue
        p += a != "-"
        q += b != "-"
        if a != "-" and b != "-":
            total += terms.match(p, q)
            last = "M"
        else:
            event = "Q" if a == "-" else "P"
            gap = terms.query_only if event == "Q" else terms.profile_only
            opening, extension = gap(p, q)
            total -= extension
            if last != event:
                total -= opening
            last = event
    return total * terms.weight


def merge(profile: Sequence[str], query: str, path: str) -> tuple[str, ...]:
    """Construct aligned rows from a legal reinsertion path."""
    width = _check_alignment(profile)
    if "-" in query:
        raise ValueError("query must be an ungapped sequence")
    rows = [[] for _ in range(len(profile) + 1)]
    i = j = 0
    for step in path:
        if step not in {"P", "Q", "D"}:
            raise ValueError("path steps must be P, Q, or D")
        use_profile = step in {"P", "D"}
        use_query = step in {"Q", "D"}
        if (use_profile and i == width) or (use_query and j == len(query)):
            raise ValueError("path consumes more than the profile or query length")
        for result, row in zip(rows[:-1], profile, strict=True):
            result.append(row[i] if use_profile else "-")
        rows[-1].append(query[j] if use_query else "-")
        i += use_profile
        j += use_query
    if (i, j) != (width, len(query)):
        raise ValueError("path must consume the entire profile and query")
    return tuple("".join(row) for row in rows)


def wsp(alignment: Sequence[str], scores: Mapping[tuple[int, int], PairTerms]) -> Number:
    return sum(pair_score(alignment[i], alignment[j], scores[i, j])
               for i, j in combinations(range(len(alignment)), 2))


def refine(
    alignment: Sequence[str], scores: Mapping[tuple[int, int], PairTerms]
) -> tuple[str, ...]:
    """Run strict singleton refinement with terms keyed by increasing row indices."""
    result = tuple(alignment)
    _check_alignment(result)
    while True:
        previous_alignment = result
        for query_row in range(len(result)):
            other = [i for i in range(len(result)) if i != query_row]
            keep = [i for i in range(len(result[query_row]))
                    if any(result[row][i] != "-" for row in other)]
            profile = ["".join(result[row][i] for i in keep) for row in other]
            query = result[query_row].replace("-", "")
            cross_terms = [
                scores[row, query_row] if row < query_row else scores[query_row, row].reversed()
                for row in other
            ]
            old = sum(pair_score(result[row], result[query_row], terms)
                      for row, terms in zip(other, cross_terms, strict=True))
            best, path = realign(profile, query, cross_terms)
            if best > old:
                aligned = merge(profile, query, path)
                result = aligned[:query_row] + (aligned[-1],) + aligned[query_row:-1]
        if result == previous_alignment:
            return result
