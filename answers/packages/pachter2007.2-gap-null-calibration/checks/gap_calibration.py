"""Exact pairwise AMAP decoding and null calibration from raw controls."""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, comb, inf


@dataclass(frozen=True)
class Posterior:
    matches: tuple
    right_size: int

    def __post_init__(self):
        if self.right_size < 0 or any(len(row) != self.right_size for row in self.matches):
            raise ValueError("inconsistent dimensions")
        if any(p < 0 for row in self.matches for p in row):
            raise ValueError("negative match marginal")
        if any(sum(row) > 1 for row in self.matches) or any(
            sum(column) > 1 for column in zip(*self.matches)
        ):
            raise ValueError("each residue can match at most once")

    @property
    def left_gaps(self):
        return tuple(1 - sum(row) for row in self.matches)

    @property
    def right_gaps(self):
        return tuple(1 - sum(row[j] for row in self.matches) for j in range(self.right_size))

    def ratios(self):
        gaps = self.right_gaps
        return tuple(tuple(ratio(p, left + right) for p, right in zip(row, gaps))
                     for row, left in zip(self.matches, self.left_gaps))

    def increments(self, gamma):
        gaps = self.right_gaps
        return tuple(tuple(2 * p - gamma * (left + right)
                           for p, right in zip(row, gaps))
                     for row, left in zip(self.matches, self.left_gaps))


def ratio(p, gap):
    if gap:
        return 2 * Q(p) / gap
    return inf if p else Q(0)


def bottleneck(posterior, minimum_matches=1):
    """Largest possible minimum edge ratio on a chain of the requested length."""
    k = minimum_matches
    n, m = len(posterior.matches), posterior.right_size
    if k < 1:
        raise ValueError("request at least one match")
    if k > min(n, m):
        return Q(0)
    values = posterior.ratios()
    if k == 1:
        return max(map(max, values))
    previous = [[inf] * (m + 1) for _ in range(n + 1)]
    for _ in range(k):
        current = [[Q(0)] * (m + 1) for _ in range(n + 1)]
        for i in range(1, n + 1):
            for j in range(1, m + 1):
                current[i][j] = max(current[i - 1][j], current[i][j - 1],
                                    min(previous[i - 1][j - 1], values[i - 1][j - 1]))
        previous = current
    return previous[n][m]


def decode(posterior, gamma):
    """Exact AMAP with minimum match count at score ties."""
    if gamma == inf:
        return ()  # Explicit abstention, also used for a zero gap denominator.
    if gamma < 0:
        raise ValueError("gap factor must be nonnegative")
    n, m = len(posterior.matches), posterior.right_size
    increments = posterior.increments(gamma)
    scores = [[(Q(0), 0)] * (m + 1) for _ in range(n + 1)]
    move = [[None] * (m + 1) for _ in range(n + 1)]
    for i in range(1, n + 1):
        for j in range(1, m + 1):
            score, neg_count = scores[i - 1][j - 1]
            value, op = max(
                (scores[i - 1][j], "up"), (scores[i][j - 1], "left"),
                ((score + increments[i - 1][j - 1], neg_count - 1), "match"),
            )
            scores[i][j], move[i][j] = value, op
    matches = []
    i, j = n, m
    while i and j:
        op = move[i][j]
        if op == "match":
            matches.append((i - 1, j - 1))
        if op != "left":
            i -= 1
        if op != "up":
            j -= 1
    return tuple(reversed(matches))


def conformal_cutoff(scores, alpha):
    """A marginal null guarantee under exchangeable calibration and test scores."""
    if not 0 < alpha < 1:
        raise ValueError("alpha must lie between zero and one")
    n = len(scores)
    k = ceil((n + 1) * (1 - alpha))
    return sorted(scores)[k - 1] if k <= n else inf


def tolerance_cutoff(scores, alpha, delta):
    """A conditional null guarantee with confidence 1-delta over iid controls."""
    if not 0 < alpha < 1 or not 0 < delta < 1:
        raise ValueError("alpha and delta must lie between zero and one")
    n = len(scores)
    tail = Q(0)
    rank = n + 1
    for k in range(n, 0, -1):
        tail += comb(n, k) * (1 - alpha) ** k * alpha ** (n - k)
        if tail > delta:
            break
        rank = k
    return sorted(scores)[rank - 1] if rank <= n else inf


def fit_gap_factor(raw_controls, scorer, alpha, minimum_matches=1, delta=None):
    """Use identical scoring for raw controls and future inputs."""
    values = [bottleneck(scorer(x, y), minimum_matches) for x, y in raw_controls]
    if delta is None:
        return conformal_cutoff(values, alpha)
    return tolerance_cutoff(values, alpha, delta)
