"""Folded SMUVE likelihood, marked recurrences, and corridor certification."""
from mpmath import mp


def power_components(shape, limit, epsilon):
    """Approximate k**(-shape), dominated globally, for 1 <= k <= limit."""
    s, tol = mp.mpf(shape), mp.mpf(epsilon)
    if s <= 1 or limit < 1 or not 0 < tol < mp.mpf("0.5"):
        raise ValueError("Expected shape > 1, a positive length, and 0 < epsilon < 1/2")
    u = mp.pi / 4
    h = min(1, 2 * mp.pi * u / mp.log1p(6 * mp.cos(u) ** (-s) / tol))
    gamma = mp.gamma(s)
    j = int(mp.floor(mp.log(tol * s * gamma / (3 * limit ** s)) / (s * h)))
    k = int(mp.ceil(mp.log(s + 1) / h))
    while True:
        z = mp.exp(k * h)
        bound = h * mp.exp(s * k * h - z) / (gamma * (-mp.expm1(-h * (z - s))))
        if bound <= tol / 3:
            break
        k += 1
    result = []
    for idx in range(min(j, k - 1), k):
        rate = mp.exp(idx * h)
        q = mp.exp(-rate)
        first = h * mp.exp(s * idx * h - rate) / ((1 + tol) * gamma)
        result.append((first, q))
    return result


def zeta_components(shape, limit, epsilon, mark_tolerance):
    """Return positive zeta and signed log-mark kernels (coefficient, ratio)."""
    s, delta = mp.mpf(shape), mp.mpf(mark_tolerance)
    if not 0 < delta < mp.mpf("0.5"):
        raise ValueError("Expected 0 < mark tolerance < 1/2")
    normalizer = mp.zeta(s)
    d = min((s - 1) / 4, delta / (4 * (1 + mp.log(limit)) ** 2))
    w = delta * d / (8 * mp.e)
    return (
        [(b / normalizer, q) for b, q in power_components(s, limit, epsilon)],
        [(b / (2 * d * normalizer), q) for b, q in power_components(s - d, limit, w)]
        + [(-b / (2 * d * normalizer), q) for b, q in power_components(s + d, limit, w)],
    )


def scale(values, scalar):
    return tuple(scalar * v for v in values)


def add(*vectors):
    return tuple(sum(coordinate) for coordinate in zip(*vectors))


ZERO = (0, 0, 0, 0)
ORIGIN = (1, 0, 0, 0)


def stream(m, n, match, gap_probability, positive_kernel, log_kernel,
           row_intervals, match_ratio_bound, match_probability=None):
    """Return (path sums, first-exit bound) for a corridor with its endpoints.

    Path sums track weight, number of match events, number of gap events, and
    sum of log gap lengths. The match callback uses positive indices. Numerical
    certification requires arithmetic capable of enclosing computed values.
    """
    kernel = [(gap_probability * d, q) for d, q in positive_kernel]
    log_kernel = [(gap_probability * d, q) for d, q in log_kernel]
    black = (ZERO, (ZERO,) * len(kernel), (0,) * len(log_kernel))
    previous, leakage = {}, 0

    def allowed(i, j):
        if not 0 <= i <= m or not 0 <= j <= n:
            return False
        lo, hi = row_intervals[i]
        return lo <= j <= hi

    if len(row_intervals) != m + 1 or any(
        not 0 <= lo <= n + 1 or not -1 <= hi <= n for lo, hi in row_intervals
    ):
        raise ValueError("Provide one valid column interval per row")
    if not allowed(0, 0) or not allowed(m, n):
        raise ValueError("The corridor must contain both endpoints")

    def advance(caches, source):
        return [add(scale(state, q), scale(source, d))
                for (d, q), state in zip(kernel, caches)]

    def advance_log(caches, source):
        return [q * state + d * source for (d, q), state in zip(log_kernel, caches)]

    def gap_exit(current_weight, states):
        return sum((d * current_weight + q * state[0]) / (1 - q)
                   for (d, q), state in zip(kernel, states))

    bound = max(match_ratio_bound, 1)
    if match_probability is not None and gap_probability < 0.5:
        bound = min(bound, max(1, match_probability * bound / (1 - 2 * gap_probability)))
    powers = [1]
    for _ in range(min(m, n)):
        powers.append(powers[-1] * bound)

    def suffix(i, j):
        return powers[min(m - i, n - j)]

    for i, (lo, hi) in enumerate(row_intervals):
        row, left = {}, ZERO
        horizontal, horizontal_log = black[1:]
        for j in range(lo, hi + 1):
            above, vertical, vertical_log = previous.get(j, black)
            given_diag = ZERO
            if i and j:
                diagonal = previous.get(j - 1, black)[0]
                given_diag = scale(diagonal, match(i, j))

            horizontal = advance(horizontal, left)
            horizontal_log = advance_log(horizontal_log, left[0])
            vertical = advance(vertical, above)
            vertical_log = advance_log(vertical_log, above[0])
            gap = add(ZERO, *horizontal, *vertical)
            value = add(
                ORIGIN if (i, j) == (0, 0) else ZERO,
                given_diag,
                gap,
                (0, given_diag[0], gap[0], sum(horizontal_log) + sum(vertical_log)),
            )
            row[j] = (value, vertical, vertical_log)
            left = value

            if j < n and not allowed(i, j + 1):
                leakage += gap_exit(value[0], horizontal) * suffix(i, j + 1)
            if i < m and not allowed(i + 1, j):
                leakage += gap_exit(value[0], vertical) * suffix(i + 1, j)
            if i < m and j < n and not allowed(i + 1, j + 1):
                leakage += value[0] * match(i + 1, j + 1) * suffix(i + 1, j + 1)
        previous = row
    return previous[n][0], leakage


def convolution(left, right):
    """Straight product for verifying the causal schedule over any coefficient type."""
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


class CausalLine:
    """A stream whose next strict-prefix convolution is ready before appending."""

    def __init__(self, size, lags, multiply=convolution):
        self.size, self.lags, self.multiply = size, lags, multiply
        self.source, self.pending = [], [0] * size

    @property
    def value(self):
        return self.pending[len(self.source)]

    def append(self, x):
        self.source.append(x)
        split = len(self.source)
        if split >= self.size:
            return
        width = split & -split
        left, stop = split - width, min(self.size, split + width)
        block = self.multiply(self.source[left:split], self.lags[:stop - left])
        for target in range(split, stop):
            self.pending[target] += block[target - left]
