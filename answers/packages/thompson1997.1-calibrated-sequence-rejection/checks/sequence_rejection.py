"""Exact Clustal segment row severity and finite-model false-exclusion cutoffs."""
from collections import defaultdict
from fractions import Fraction


def profile_scores(alignment, weights, matrix):
    """Signed weighted leave-one-out scores using zero matrix scores for gaps."""
    if len(alignment) < 2 or len(alignment) != len(weights):
        raise ValueError("supply weights for at least two rows")
    weights = [Fraction(weight) for weight in weights]
    if min(weights) <= 0:
        raise ValueError("row weights must be positive")
    total = sum(weights)
    profile_rows = [[] for _ in alignment]
    for column in zip(*alignment, strict=True):
        residue_counts = defaultdict(Fraction)
        for residue, mass in zip(column, weights):
            if residue != "-":
                residue_counts[residue] += mass
        full_profile = {
            residue: sum(mass * Fraction(matrix[residue, other]) for other, mass in residue_counts.items())
            for residue in residue_counts
        }
        for i, residue in enumerate(column):
            if residue == "-":
                profile_rows[i].append(None)
                continue
            self_score = weights[i] * Fraction(matrix[residue, residue])
            profile_rows[i].append((full_profile[residue] - self_score) / (total - weights[i]))
    return profile_rows


def loss_step(loss, score):
    return 0 if score is None else max(0, loss - score)


def row_severity(scores):
    """Stream the largest loss attained on a gap-delimited marked component."""
    loss, severity = 0, 0
    for score in scores:
        loss = loss_step(loss, score)
        severity = max(severity, loss)
    return severity


def rejected_rows(scored_rows, cutoffs):
    """Return zero-based row indices for exclusion, in original database order."""
    rejected = []
    for index, (row, cutoff) in enumerate(zip(scored_rows, cutoffs, strict=True)):
        if cutoff <= 0:
            raise ValueError("row cutoffs must be positive")
        if row_severity(row) >= cutoff:
            rejected.append(index)
    return rejected


def display_mask(scores, *, clear_zeros=True):
    """Two cleaned directional passes, before any length filter."""
    scores = list(scores)

    def forward(row):
        loss, calls = 0, []
        for score in row:
            loss = loss_step(loss, score)
            calls.append(loss > 0)
        next_is_marked = False
        for j in reversed(range(len(row))):
            score = row[j]
            if calls[j] and not next_is_marked and (score > 0 or (clear_zeros and score == 0)):
                calls[j] = False
            next_is_marked = calls[j]
        return calls

    return [f and b for f, b in zip(forward(scores), reversed(forward(scores[::-1])))]


def integer_lattice(scores, scale):
    """Express rational profile scores on a supplied common integer lattice."""
    scaled_scores = []
    if not isinstance(scale, int) or scale <= 0:
        raise ValueError("scale must be a positive integer")
    for score in scores:
        if score is None:
            scaled_scores.append(None)
        else:
            value = Fraction(score) * scale
            if value.denominator != 1:
                raise ValueError("scale does not represent every input score exactly")
            scaled_scores.append(value.numerator)
    return scaled_scores


def validate_markov_model(initial, kernels):
    if not initial or any(not isinstance(prob, (int, Fraction)) or prob < 0 for prob in initial.values()) or sum(initial.values()) != 1:
        raise ValueError("initial state probabilities must sum to one")
    states = set(initial)
    for kernel in kernels:
        if set(kernel) != states:
            raise ValueError("supply transition probabilities for every state")
        for transitions in kernel.values():
            if any(
                target not in states or (score is not None and not isinstance(score, int))
                or not isinstance(prob, (int, Fraction)) or prob < 0
                for target, score, prob in transitions
            ) or sum(p for _, _, p in transitions) != 1:
                raise ValueError("transition rows need integer scores and nonnegative mass summing to one")


def absorption_tail(initial, kernels, threshold):
    """Return the exact probability of rejection in the finite integer-score model."""
    if not isinstance(threshold, int) or threshold < 1:
        raise ValueError("a positive integer threshold is required")
    validate_markov_model(initial, kernels)
    return calculate_tail(initial, kernels, threshold)


def calculate_tail(initial, kernels, threshold):
    surviving = {(state, 0): Fraction(prob) for state, prob in initial.items() if prob}
    for kernel in kernels:
        updated = defaultdict(Fraction)
        for (state, loss), mass in surviving.items():
            for target, score, prob in kernel[state]:
                next_loss = loss_step(loss, score)
                if prob and next_loss < threshold:
                    updated[target, next_loss] += mass * prob
        surviving = updated
    return 1 - sum(surviving.values())


def calibrated_threshold(initial, kernels, alpha):
    """Find the smallest positive integer threshold with null tail at most alpha."""
    alpha = Fraction(alpha)
    if not 0 <= alpha <= 1:
        raise ValueError("alpha must be in [0, 1]")
    validate_markov_model(initial, kernels)
    low = 1
    high = 1 + sum(
        max(0, max(
            (-score for choices in kernel.values() for _, score, _ in choices if score is not None),
            default=0,
        ))
        for kernel in kernels
    )
    while low < high:
        middle = (low + high) // 2
        if calculate_tail(initial, kernels, middle) <= alpha:
            high = middle
        else:
            low = middle + 1
    return low


def independent_model(score_distributions):
    """Encode independent position-specific score distributions with one state."""
    return {0: Fraction(1)}, [
        {0: [(0, score, Fraction(prob)) for score, prob in distribution.items()]}
        for distribution in score_distributions
    ]
