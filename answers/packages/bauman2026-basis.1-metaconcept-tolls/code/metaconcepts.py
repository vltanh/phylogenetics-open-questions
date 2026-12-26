"""Coefficient conversions for first-order binary tree balance metaconcepts."""

from fractions import Fraction


def normalized_daughter_toll(n, toll):
    """Remove the unique size-only potential with value zero at one leaf."""
    potential = {1: Fraction(0)}
    for size in range(2, n + 1):
        potential[size] = potential[size - 1] + toll[1, size - 1]
    normalized = {(a, b): value - potential[a + b] + potential[a] + potential[b]
                  for (a, b), value in toll.items()}
    return potential[n], normalized


def clade_coefficients(n, balance):
    """Convert an exact imbalance-value toll to clade coefficients, if possible.

    balance[d] gives the BVM's coefficient at imbalance d, for 0 <= d <= n-2.
    None denotes an unrepresentable statistic. No constraints on coefficients
    such as monotonicity or positivity are imposed.
    """
    balance = tuple(map(Fraction, balance))
    if len(balance) != max(n - 1, 0) or n < 1:
        raise ValueError("expected one balance coefficient per attainable imbalance")
    if n == 1:
        return {}
    if n == 2:
        return {2: balance[0]}
    if n == 3:
        return {2: balance[0], 3: balance[1]}
    square = (balance[2] - balance[0]) / 4 if n >= 5 else Fraction(0)
    parity = (square + balance[0] - balance[1]) / 2
    constant = balance[0] - parity

    def interior(d):
        return square * d**2 + parity * (-1)**d + constant

    if any(balance[d] != interior(d) for d in range(n - 2)):
        return None
    coefficients = {size: interior(size) for size in range(2, n + 1)}
    coefficients[n - 1] += balance[n - 2] - interior(n - 2)
    coefficients[n] += square * (-2*n*n + 2*n)
    return coefficients


def realize_profile(n, counts):
    """Recover a binary tree from its nonnegative integral daughter profile."""
    if n < 1 or any(not (1 <= a <= b and a + b <= n and isinstance(k, int) and k >= 0)
                    for (a, b), k in counts.items()) or sum(counts.values()) != n - 1:
        raise ValueError("invalid sizes or multiplicities")
    pools = {s: [] for s in range(1, n + 1)}
    pools[1] = [None] * n
    productions = [[] for _ in range(n + 1)]
    for (a, b), count in counts.items():
        if count:
            productions[a + b].append((a, b, count))
    for s in range(2, n + 1):
        for a, b, count in productions[s]:
            for _ in range(count):
                if not pools[a] or not pools[b] or (a == b and len(pools[a]) < 2):
                    raise ValueError("daughter profile violates the size-flow equations")
                pools[s].append((pools[a].pop(), pools[b].pop()))
    if len(pools[n]) != 1 or any(pools[s] for s in range(1, n)):
        raise ValueError("daughter profile violates the size-flow equations")
    return pools[n][0]
