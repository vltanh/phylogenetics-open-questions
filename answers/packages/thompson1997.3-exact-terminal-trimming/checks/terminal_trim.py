"""Reference rational implementation of the manuscript's alignment trimming."""
from fractions import Fraction
from itertools import accumulate


def profile_scores(alignment, weights, matrix):
    """Weighted leave-one-out scores, with zero matrix entries for profile gaps."""
    if len(alignment) < 2 or len(weights) != len(alignment):
        raise ValueError("supply a positive weight per row for at least two rows")
    weights = list(map(Fraction, weights))
    if any(weight <= 0 for weight in weights):
        raise ValueError("row weights must be positive")
    weight_sum = sum(weights)
    scores = [[] for _ in alignment]
    for column in zip(*alignment, strict=True):
        counts = {}
        for residue, weight in zip(column, weights):
            if residue != "-":
                counts[residue] = counts.get(residue, 0) + weight
        profile = {
            residue: sum(mass * Fraction(matrix[residue, other]) for other, mass in counts.items())
            for residue in counts
        }
        for row, residue, weight in zip(scores, column, weights):
            if residue == "-":
                row.append(None)
            else:
                own = weight * Fraction(matrix[residue, residue])
                row.append((profile[residue] - own) / (weight_sum - weight))
    return scores


def forward_marks(scores):
    """Negative runs after the forward reset scan and trailing sign cleanup."""
    raw = []
    total = 0
    for score in scores:
        total = 0 if score is None else min(0, total + score)
        raw.append(total < 0)
    following_mark = False
    for index in range(len(scores) - 1, -1, -1):
        score = scores[index]
        if raw[index] and not following_mark and score >= 0:
            raw[index] = False
        following_mark = raw[index]
    return raw


def low_scoring_marks(scores):
    scores = list(scores)
    return [
        f and b
        for f, b in zip(forward_marks(scores), reversed(forward_marks(scores[::-1])))
    ]


def prefix_sums(values):
    return list(accumulate(values, initial=0))


def optimal_cut(gains, occupied, minimum, *, left_cap=None, right_floor=0, costs=(0, 0)):
    """Return (left, right, net gain), with retained half-open boundaries."""
    size = len(gains)
    if left_cap is None:
        left_cap = size
    if (not isinstance(left_cap, int) or not isinstance(right_floor, int)
            or not (0 <= left_cap <= size and 0 <= right_floor <= size)):
        raise ValueError("invalid boundary limits")
    left_cost, right_cost = costs
    if left_cost < 0 or right_cost < 0:
        raise ValueError("end charges must be nonnegative")
    limits = [min(right, left_cap) for right in range(size + 1)]
    for row, demand in zip(occupied, minimum, strict=True):
        if len(row) != size or any(cell not in (0, 1) for cell in row):
            raise ValueError("occupancy requires one Boolean entry per unit")
        if not isinstance(demand, int) or demand < 0:
            raise ValueError("minimum retention must be a nonnegative integer")
        counts = prefix_sums(row)
        if demand > counts[-1]:
            raise ValueError("minimum retention exceeds input residue count")
        largest = -1
        for right, count in enumerate(counts):
            while largest < right and counts[largest + 1] + demand <= count:
                largest += 1
            limits[right] = min(limits[right], largest)
    prefix = prefix_sums(gains)
    left_scores = [gain - (left_cost if left else 0) for left, gain in enumerate(prefix)]
    next_left = 0
    best_left = 0
    best = (0, size, 0)
    for right in range(right_floor, size + 1):
        if limits[right] < 0:
            continue
        while next_left <= limits[right]:
            if left_scores[next_left] > left_scores[best_left]:
                best_left = next_left
            next_left += 1
        suffix = prefix[-1] - prefix[right] - (right_cost if right < size else 0)
        candidate = (best_left, right, left_scores[best_left] + suffix)
        if cut_key(candidate) > cut_key(best):
            best = candidate
    return best


def cut_key(cut):
    left, right, value = cut
    return (value, right - left, -left)


def trim_rows(alignment, marks, minimum, *, threshold, caps=None, costs=(0, 0)):
    """Crop each row at biological residue coordinates and replace cropped cells by gaps."""
    threshold = Fraction(threshold)
    if not 0 < threshold < 1:
        raise ValueError("threshold must be in (0, 1)")
    if caps is None:
        caps = [(None, 0)] * len(alignment)
    if not alignment or any(len(row) != len(alignment[0]) for row in alignment):
        raise ValueError("supply a nonempty rectangular alignment")
    output, cuts = [], []
    for row, mark, demand, (cap, floor) in zip(alignment, marks, minimum, caps, strict=True):
        if len(row) != len(mark):
            raise ValueError("mask must match row length")
        positions = [
            j for j, cell in enumerate(row) if cell != "-"
        ]
        gains = [int(mark[j]) - threshold for j in positions]
        left, right, gain = optimal_cut(
            gains, [[True] * len(positions)], [demand],
            left_cap=cap, right_floor=floor, costs=costs
        )
        cropped = list(row)
        for j in positions[:left] + positions[right:]:
            cropped[j] = "-"
        output.append("".join(cropped))
        cuts.append((left, right, gain))
    return output, cuts


def trim_columns(alignment, marks, minimum, weights, *, threshold, **options):
    """Choose one interval of columns using weighted marks and per-row retention."""
    threshold = Fraction(threshold)
    if not 0 < threshold < 1:
        raise ValueError("threshold must be in (0, 1)")
    if not alignment:
        raise ValueError("supply a nonempty rectangular alignment")
    size = len(alignment[0])
    gains = [Fraction(0)] * size
    for row, mark, weight in zip(alignment, marks, weights, strict=True):
        weight = Fraction(weight)
        if len(row) != size or weight <= 0:
            raise ValueError("supply a rectangular alignment and positive row weights")
        for j, (cell, marked) in enumerate(zip(row, mark, strict=True)):
            if cell != "-":
                gains[j] += weight * (int(marked) - threshold)
    occupied = ([cell != "-" for cell in row] for row in alignment)
    cut = optimal_cut(gains, occupied, minimum, **options)
    left, right, _ = cut
    return [row[left:right] for row in alignment], cut


def rank_pvalue(target, controls):
    """Upper-tail rank with ties counted against trimming."""
    controls = list(controls)
    return Fraction(1 + sum(value >= target for value in controls), len(controls) + 1)


def allow_trim(target, controls, alpha):
    """Apply the positive-gain and complete-null weak-rank decision rule."""
    alpha = Fraction(alpha)
    if not 0 <= alpha <= 1:
        raise ValueError("alpha must be in [0, 1]")
    return target > 0 and rank_pvalue(target, controls) <= alpha
