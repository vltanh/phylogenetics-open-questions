"""A temporal NET-HMM with local transfer options and exact rational JC messages."""

import json
from copy import copy
from fractions import Fraction as F

from beam import optimize, probability, scan

DNA = "ACGT"


def leaf(base):
    return tuple(F(letter == base) for letter in DNA)


def channel(message, fidelity):
    shared = (1 - fidelity) * sum(message) / 4
    return tuple(shared + fidelity * p for p in message)


def product(left, right):
    return tuple(x * y for x, y in zip(left, right))


def gadget(triple, fidelity, split):
    """Return conditional likelihood vectors for the organismal and transfer trees."""
    x, y, z = map(leaf, triple)

    def edge(vector, n):
        return channel(vector, fidelity**n)

    ordinary = product(edge(x, 4), edge(product(edge(y, 3), edge(z, 3)), 1))
    transfer = product(edge(product(edge(x, 4 - split), edge(z, 4 - split)), split), edge(y, 4))
    return ordinary, transfer


def combine(local, fidelity):
    """Join adjacent subnetworks until one root remains. Lift an odd final tip."""
    while len(local) > 1:
        nxt = [
            product(channel(local[i], fidelity), channel(local[i + 1], fidelity))
            for i in range(0, len(local) - 1, 2)
        ]
        if len(local) % 2:
            nxt.append(channel(local[-1], fidelity))
        local = nxt
    return sum(local[0]) / 4


class Mosaic:
    """Positive initial probabilities, single-bit transitions and temporal transfers.

    A column is a DNA string ordered by successive leaf triples. Transfers are
    specified by zero-based triple indices. Split time is measured below each
    triple root. A unit edge has the supplied rational JC fidelity.
    """

    def __init__(
        self, columns, transfers, fidelity=F(4, 5), speed=F(1, 100), tail=F(1, 10000), split=2
    ):
        columns = tuple(columns)
        if not columns or not columns[0] or len(columns[0]) % 3:
            raise ValueError("Expected a nonempty alignment on complete triples.")
        if any(len(col) != len(columns[0]) or set(col) - set(DNA) for col in columns):
            raise ValueError("Invalid alignment.")
        n = len(columns[0]) // 3
        self.length = len(columns)
        self.transfers = tuple(sorted(transfers))
        self.coords = {j: i for i, j in enumerate(self.transfers)}
        self.r = len(self.transfers)
        if len(self.coords) != self.r or any(j not in range(n) for j in self.coords):
            raise ValueError("Invalid transfer indices.")
        self.size = 1 << self.r
        self.speed = probability(speed)
        self.tail = probability(tail)
        self.fidelity = f = probability(fidelity)
        if not all((self.tail, 0 < self.speed < 1, 0 < f < 1, split in (2, 3))):
            raise ValueError("Expected positive rates and an internal split.")
        self.rows = {}
        self.options = []
        self.caps = []
        for col in columns:
            pairs = [gadget(col[i : i + 3], f, split) for i in range(0, len(col), 3)]
            for i in range(n):
                if i not in self.coords:
                    pairs[i] = (pairs[i][0],) * 2
            self.options.append(pairs)
            self.caps.append(
                tuple(combine([tuple(map(op, a, b)) for a, b in pairs], f) for op in (min, max))
            )

    def seed(self, width):
        initial = dict.fromkeys(range(min(width, self.size)), self.tail / self.size)
        initial[0] += 1 - self.tail
        return initial

    def row(self, site, x):
        if x in self.rows:
            return self.rows[x]
        rates = {
            x ^ (1 << i): self.speed * (1 + ((x >> i) & 1)) / (2 * self.r) for i in range(self.r)
        }
        rates[x] = 1 - sum(rates.values())
        return rates

    def bounds(self, site):
        return self.caps[site]

    def emit(self, site, x):
        local = [
            pair[(x >> self.coords[j]) & 1] if j in self.coords else pair[0]
            for j, pair in enumerate(self.options[site])
        ]
        return combine(local, self.fidelity)

    def refit(self, score, strength=F(1, 100)):
        """Propose a sparse transition fit from restricted posterior counts."""
        if score.counts is None or strength <= 0 or type(strength) not in (F, int):
            raise ValueError("Expected posterior counts and positive smoothing.")
        proposal = copy(self)
        proposal.rows = self.rows.copy()
        for x in {x for x, _ in score.counts}:
            row = self.row(1, x)
            smoothed = {y: score.counts.get((x, y), 0) + strength * p for y, p in row.items()}
            total = sum(smoothed.values())
            proposal.rows[x] = {y: n / total for y, n in smoothed.items()}
        return proposal


def demo(n=12):
    """Compare a branch fit, a split location, an edge insertion and a row update."""
    columns = ["ACC" * n] * 3 + ["ACA" + "ACC" * (n - 1)] * 6
    base = Mosaic(columns, range(n - 1))
    initial = scan(base, 2)
    menu = {
        "incumbent": base,
        "fidelity": Mosaic(columns, range(n - 1), fidelity=F(2, 5)),
        "position": Mosaic(columns, range(n - 1), split=3),
        "insert": Mosaic(columns, range(n)),
        "transition": base.refit(initial),
    }
    choice = optimize(menu, 2, limit=4)
    winner = choice.scores[choice.name]
    return {
        "selected": choice.name,
        "certified": choice.certified,
        "strict_gain": winner.lower > choice.scores["incumbent"].upper,
        "posterior_below_0.008": winner.posterior_error < F(1, 125),
        "relative_regret_bound": float(choice.gap / winner.lower),
        "emission_calls": choice.emissions + initial.emissions,
        "full_emission_table_entries": sum(m.size * m.length for m in menu.values()),
        "widths": choice.widths,
        "path": winner.path,
        "path_certified": winner.global_path,
        "posterior_error_bound": float(winner.posterior_error),
    }


if __name__ == "__main__":
    print(json.dumps(demo(), indent=2))
