"""Exact orthant witnesses for distinct geodesics across adjacent BHV levels."""

from dataclasses import dataclass
from fractions import Fraction


def split(part, universe):
    return min(part, universe ^ part)


def compatible(a, b, universe):
    return not all((a & b, a & (universe ^ b), (universe ^ a) & b,
                    (universe ^ a) & (universe ^ b)))


def split_lifts(part, retained, universe):
    """Lift a lower internal split twice by attaching a new tip to its edge."""
    return split(part, universe), split(retained ^ part, universe)


def restrict_partition(part, retained):
    left = part & retained
    right = retained ^ left
    if left.bit_count() < 2 or right.bit_count() < 2:
        return None
    return split(left, retained)


def squared_distance(first, second):
    """Squared Euclidean distance in one orthant or on common coordinates."""
    return sum((first.get(key, 0) - second.get(key, 0)) ** 2
               for key in first.keys() | second.keys())


def unit_pair(a, b, c):
    first, second = Fraction(a, c), Fraction(b, c)
    if first <= 0 or second <= 0 or first * first + second * second != 1:
        raise ValueError("expected two strictly positive rational unit coordinates")
    return first, second


@dataclass(frozen=True)
class Witness:
    retained: int
    universe: int
    first_split: int
    second_split: int
    first_shared: dict
    second_shared: dict
    first_radius: Fraction
    second_radius: Fraction
    missing_pendant: Fraction
    first_direction: tuple[Fraction, Fraction]

    @property
    def distance_squared(self):
        return ((self.first_radius + self.second_radius)**2 + self.missing_pendant**2
                + squared_distance(self.first_shared, self.second_shared))

    @property
    def star_time(self):
        return self.first_radius / (self.first_radius + self.second_radius)

    def point(self, t, end_direction):
        """Full-level lift at normalized constant speed; the t=1 endpoint prunes."""
        point = {key: (1 - t) * length + t * self.second_shared[key]
                 for key, length in self.first_shared.items()}
        point["pendant", self.universe ^ self.retained] = (1 - t) * self.missing_pendant
        first_remaining = self.first_radius - t * (self.first_radius + self.second_radius)
        if first_remaining >= 0:
            central = self.first_split
            radius = first_remaining
            direction = self.first_direction
        else:
            central = self.second_split
            radius = -first_remaining
            direction = end_direction
        for full_split, weight in zip(split_lifts(central, self.retained, self.universe), direction):
            point["internal", full_split] = radius * weight
        return point


def nni_witness(n, *, shift=Fraction(0)):
    """The four incident groups are three single tips and one rooted caterpillar.

    Labels are bit masks. An extra label is attached along each NNI central edge.
    The returned shared coordinates are explicit positive pendant/internal lengths.
    """
    if n < 5:
        raise ValueError("a central NNI and extra tip require at least five labels")
    retained = (1 << (n - 1)) - 1
    universe = (1 << n) - 1
    first_split = split(1 | 2, retained)
    second_split = split(1 | 4, retained)
    shared = {("pendant", 1 << i): Fraction(20 + i) for i in range(n - 1)}
    arm = 1 << 3
    for i in range(4, n - 1):
        arm |= 1 << i
        shared["internal", split(arm, universe)] = Fraction(i, 2)
    moved_shared = shared | {("pendant", 1): shared["pendant", 1] + shift}
    witness = Witness(retained, universe, first_split, second_split, shared, moved_shared,
                      Fraction(1), Fraction(2), Fraction(1), unit_pair(3, 4, 5))
    minimum_pendant = min(length for (kind, _), length in shared.items() if kind == "pendant")
    if witness.distance_squared >= minimum_pendant ** 2:
        raise ValueError("shift exceeds the strict pendant bound")
    return witness
