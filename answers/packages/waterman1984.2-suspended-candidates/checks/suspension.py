"""Waterman's explicit scan with lazy crossover events, alongside the full recurrence."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Instance:
    n: int
    opener: int
    slope: int
    subs: tuple
    middle: int
    shock: int

    def gap(self, d):
        if d == 0:
            return 0
        if not 1 <= d <= self.n:
            raise ValueError("Gap length outside the input.")
        return self.opener + self.slope * d - d * d


def example(m):
    if not isinstance(m, int) or m < 1:
        raise ValueError("Expected a positive scale.")
    n = 16 * m
    L = 2 * m
    a = 64 * m * m + 14 * m
    delta = 32 * m * m
    g = 4096 * m * m
    subs = tuple(
        2 * a - 28 * m - (delta if k == L else 0) if k <= L else 2 * g
        for k in range(1, n + 1)
    )
    return Instance(n, g, a, subs, L, delta)


def full_dp(instance):
    n = instance.n
    w = [instance.gap(d) for d in range(n + 1)]
    costs = [w.copy()]
    for i in range(1, n + 1):
        row = [w[i]]
        for j, sub in enumerate(instance.subs, 1):
            row.append(
                min(
                    costs[i - 1][j - 1] + sub,
                    min(row[h] + w[j - h] for h in range(j)),
                    min(costs[h][j] + w[i - h] for h in range(i)),
                )
            )
        costs.append(row)
    return costs


def scan(row, w, strict_wake=False, eager=False, quadratic=False):
    """For each cell return its minimum, probes, winner and wake schedule.

    The winner discards all greater old indices for later cells. A cheaper
    fresh curve suspends the old curve until their first future crossing.
    Integer binary search makes no assumptions beyond single crossing.
    """
    n = len(row) - 1
    wake = {}
    observations = {}
    for j in range(1, n + 1):
        fresh = j - 1
        awake = [h for h, time in wake.items() if time <= j]
        probes = set(awake)
        values = {h: row[h] + w[j - h] for h in awake}
        fv = row[fresh] + w[1]
        values[fresh] = fv
        winner = min(values, key=lambda h: (values[h], h))
        minimum = values[winner]
        if eager and fv == minimum:
            for h in wake:
                values[h] = row[h] + w[j - h]
                probes.add(h)
        for h in list(wake):
            if h > winner:
                del wake[h]
            elif h in values and fv < values[h]:
                # Binary search for the first future time when h competes with fresh.
                lo, hi = j + 1, n + 1
                if quadratic:
                    # For w(d)=g+a*d-d², the old cost excess falls by 2(fresh-h) per step.
                    rate = 2 * (fresh - h)
                    excess = values[h] - fv
                    steps = (
                        excess // rate + 1
                        if strict_wake
                        else (excess + rate - 1) // rate
                    )
                    lo = hi = min(n + 1, j + steps)
                while lo < hi:
                    mid = (lo + hi) // 2
                    diff = row[h] + w[mid - h] - row[fresh] - w[mid - fresh]
                    if diff < 0 or (diff == 0 and not strict_wake):
                        hi = mid
                    else:
                        lo = mid + 1
                if lo > n:
                    del wake[h]
                else:
                    wake[h] = lo
        if winner == fresh:
            wake[fresh] = j + 1
        observations[j] = (minimum, probes, winner, wake.copy())
    return observations
