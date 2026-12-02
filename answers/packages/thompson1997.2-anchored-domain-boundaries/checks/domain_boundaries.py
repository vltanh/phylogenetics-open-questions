"""Exact signed affine boundaries around matched seed positions."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


@dataclass(frozen=True)
class Homologue:
    scores: list
    anchor: tuple
    query_gap: tuple = (2, 1)
    target_gap: tuple = (2, 1)
    weight: Fraction = Fraction(1)

    def __post_init__(self):
        width = len(self.scores[0]) if self.scores else 0
        if not width or any(len(row) != width for row in self.scores):
            raise ValueError("supply a nonempty rectangular score matrix")
        q, t = self.anchor
        if not (0 <= q < len(self.scores) and 0 <= t < width):
            raise ValueError("seed coordinates are outside the score matrix")
        if self.weight <= 0 or min(*self.query_gap, *self.target_gap) < 0:
            raise ValueError("weights must be positive and gap costs nonnegative")


def plus(value, increment):
    return None if value is None else value + increment


def best(candidates):
    return max((value for value in candidates if value is not None), default=None)


def smith_waterman_seed(scores, query_gap=(2, 1), target_gap=(2, 1)):
    """Return a central matched pair of a best positive affine local hit, or None."""
    m, n = len(scores), len(scores[0])
    values = {}
    predecessors = {}
    terminal = None
    terminal_score = 0
    for i, j in product(range(m), range(n)):
        match = (i, j, "match")
        choice = [
            (values[i - 1, j - 1, state], (i - 1, j - 1, state))
            for state in ("match", "query", "target")
            if (i - 1, j - 1, state) in values and values[i - 1, j - 1, state] > 0
        ]
        prior, parent = max(choice, key=lambda pair: pair[0], default=(0, None))
        values[match] = prior + scores[i][j]
        predecessors[match] = parent
        if values[match] > terminal_score:
            terminal, terminal_score = match, values[match]

        for state, before, costs in (
            ("query", (i - 1, j), query_gap),
            ("target", (i, j - 1), target_gap),
        ):
            options = [
                (values[(*before, previous)] - cost, (*before, previous))
                for previous, cost in zip(("match", state), costs)
                if (*before, previous) in values
            ]
            if options:
                value, parent = max(options, key=lambda pair: pair[0])
                event = (i, j, state)
                values[event] = value
                predecessors[event] = parent

    paired = []
    while terminal is not None:
        i, j, state = terminal
        if state == "match":
            paired.append((i, j))
        terminal = predecessors[terminal]
    paired.reverse()
    return paired[len(paired) // 2] if paired else None


def endpoint_scores(sample, direction):
    """Anchored affine match-ending score for every reachable endpoint.

    Direction -1 computes prefix scores in reversed coordinates. The seed score
    is excluded in both directions. Gap costs are indexed by consumed sequence.
    """
    u, v = sample.anchor
    m, n = len(sample.scores), len(sample.scores[0])
    q_extent, t_extent = (u, v) if direction == -1 else (m - 1 - u, n - 1 - v)
    match = [[None] * (t_extent + 1) for _ in range(q_extent + 1)]
    qgap = [[None] * (t_extent + 1) for _ in range(q_extent + 1)]
    tgap = [[None] * (t_extent + 1) for _ in range(q_extent + 1)]
    match[0][0] = 0

    for i, j in product(range(q_extent + 1), range(t_extent + 1)):
        if i and j:
            previous = best(table[i - 1][j - 1] for table in (match, qgap, tgap))
            match[i][j] = plus(previous, sample.scores[u + direction * i][v + direction * j])
        if i:
            opening, extension = sample.query_gap
            qgap[i][j] = best((plus(match[i - 1][j], -opening), plus(qgap[i - 1][j], -extension)))
        if j:
            opening, extension = sample.target_gap
            tgap[i][j] = best((plus(match[i][j - 1], -opening), plus(tgap[i][j - 1], -extension)))

    return {
        (u + direction * i, v + direction * j): value
        for i, row in enumerate(match)
        for j, value in enumerate(row)
        if value is not None
    }


def combine_endpoint_scores(samples, direction):
    """Return common query endpoint scores and tied target choices by endpoint."""
    total = None
    ties = []
    for sample in samples:
        by_query = {}
        for (query, target), score in endpoint_scores(sample, direction).items():
            if query not in by_query or score > by_query[query][0]:
                by_query[query] = (score, [target])
            elif score == by_query[query][0]:
                by_query[query][1].append(target)
        if total is None:
            total = {query: sample.weight * score for query, (score, _) in by_query.items()}
        else:
            total = {
                query: combined + sample.weight * by_query[query][0]
                for query, combined in total.items()
                if query in by_query
            }
        ties.append({query: candidates for query, (_, candidates) in by_query.items()})
    return total, ties


def domain_boundaries(samples):
    """Return common left and right score tables and the tied per-homologue endpoints."""
    if not samples or len({len(sample.scores) for sample in samples}) != 1:
        raise ValueError("supply one or more homologues of the same query")
    left, left_ties = combine_endpoint_scores(samples, -1)
    right, right_ties = combine_endpoint_scores(samples, 1)
    if not left or not right:
        return None
    anchor_score = 0
    for sample in samples:
        u, v = sample.anchor
        anchor_score += sample.weight * sample.scores[u][v]
    left_maximum, right_maximum = max(left.values()), max(right.values())
    return {
        "score": anchor_score + left_maximum + right_maximum,
        "left": left,
        "right": right,
        "starts": {q: [choices[q] for choices in left_ties] for q in left if left[q] == left_maximum},
        "ends": {q: [choices[q] for choices in right_ties] for q in right if right[q] == right_maximum},
    }


def perturbation_band(scores, bound):
    """Every maximizer after a uniform score change of at most bound lies here."""
    if bound < 0:
        raise ValueError("a perturbation bound must be nonnegative")
    cutoff = max(scores.values()) - 2 * bound
    return {endpoint for endpoint, score in scores.items() if score >= cutoff}
