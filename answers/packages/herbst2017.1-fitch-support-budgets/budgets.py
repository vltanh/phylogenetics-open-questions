"""Height cutoffs for a fixed Fitch root-state support budget."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction


def cutoffs(states, budget):
    if states < 1 or budget < 1:
        raise ValueError("positive alphabet and support budget required")
    heights = [0, 0]
    for available in range(2, budget + 1):
        best = 0
        for left in range(1, available // 2 + 1):
            a, b = heights[left], heights[available - left]
            best = max(best, min(a + states, b + states, (a + b + states + 1) // 2))
        heights.append(best)
    return heights[1:]


def dyadic_depth(budget):
    level = budget.bit_length() - 1
    return level + Fraction(budget - 2**level, 2**level)


@dataclass(frozen=True)
class Tail:
    """For all integer t >= start the function equals slope*t + intercept."""
    slope: int
    intercept: int
    start: int = 0

    def __add__(self, other):
        return Tail(self.slope + other.slope, self.intercept + other.intercept,
                    max(self.start, other.start))

    def half(self):
        if self.slope % 2:
            raise ValueError("modulus does not clear division by two")
        return Tail(self.slope // 2, self.intercept // 2, self.start)


def envelope(lines, maximum):
    sign = 1 if maximum else -1
    winner = max(lines, key=lambda line: (sign * line.slope, sign * line.intercept))
    start = max(line.start for line in lines)
    for line in lines:
        slope_gap = sign * (winner.slope - line.slope)
        if slope_gap:
            initial_gap = sign * (line.intercept - winner.intercept)
            start = max(start, -((-initial_gap) // slope_gap))
    return Tail(winner.slope, winner.intercept, start)


def alphabet_tail(budget, residue):
    """Return a proved tail on p = residue + 2**(budget-1)*t, r = 2p."""
    modulus = 2 ** (budget - 1)
    if not 1 <= residue <= modulus:
        raise ValueError("residue must lie between 1 and the modulus")
    states = Tail(2 * modulus, 2 * residue)
    one = Tail(0, 1)
    rows = [Tail(0, 0), Tail(0, 0)]
    for available in range(2, budget + 1):
        options = []
        for left in range(1, available // 2 + 1):
            a, b = rows[left], rows[available - left]
            options.append(envelope([a + states, b + states, (a + b + states + one).half()],
                                    maximum=False))
        rows.append(envelope(options, maximum=True))
    return rows[-1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("states", type=int)
    parser.add_argument("budget", type=int)
    args = parser.parse_args()
    for size, height in enumerate(cutoffs(args.states, args.budget), 1):
        print(size, height)
