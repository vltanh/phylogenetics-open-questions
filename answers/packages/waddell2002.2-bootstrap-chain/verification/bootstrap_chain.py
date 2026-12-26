"""A cached finite-candidate bootstrap chain over rational site likelihoods."""

import argparse
import json
import math
from fractions import Fraction
from pathlib import Path
from random import Random


def conditional(scores, weights, power):
    """Normalize the powered likelihoods, or retain only maximum-score ties."""
    best = max(scores)
    if power is None:
        mass = [weight if score == best else Fraction(0)
                for score, weight in zip(scores, weights)]
    else:
        mass = [weight * (score / best) ** power
                for score, weight in zip(scores, weights)]
    total = sum(mass)
    return tuple(value / total for value in mass)


class CachedBootstrap:
    def __init__(self, likelihoods, priors, indices, include_original=False):
        self.likelihoods = tuple(tuple(Fraction(x) for x in row) for row in likelihoods)
        self.priors = tuple(Fraction(w) for w in priors)
        if not self.likelihoods or not self.likelihoods[0] or not indices:
            raise ValueError("at least one tree, observed site and bootstrap position are required")
        self.n = len(self.likelihoods[0])
        if any(len(row) != self.n or any(x <= 0 or x > 1 for x in row)
               for row in self.likelihoods):
            raise ValueError("likelihood rows must have the same length and values in (0, 1]")
        if len(self.priors) != len(self.likelihoods) or any(w <= 0 for w in self.priors):
            raise ValueError("provide one positive prior weight per candidate")
        if any(i < 0 or i >= self.n for i in indices):
            raise ValueError("bootstrap positions must index observed sites")
        self.indices = list(indices)
        self.scores = [
            math.prod(row[i] for i in self.indices)
            * (math.prod(row) if include_original else 1)
            for row in self.likelihoods
        ]

    def refresh(self, rng, refresh_size):
        positions = rng.sample(range(len(self.indices)), refresh_size)
        replacements = [(h, self.indices[h], rng.randrange(self.n)) for h in positions]
        for j, row in enumerate(self.likelihoods):
            for _, old, new in replacements:
                self.scores[j] *= row[new] / row[old]
        for h, _, new in replacements:
            self.indices[h] = new

    def probabilities(self, power):
        return conditional(self.scores, self.priors, power)


def estimate(likelihoods, priors, m, refresh_size, steps, seed, power, include_original):
    if not 1 <= refresh_size <= m or steps < 1:
        raise ValueError("require 1 <= refresh <= bootstrap size and positive steps")
    rng = Random(seed)
    indices = [rng.randrange(len(likelihoods[0])) for _ in range(m)]
    chain = CachedBootstrap(likelihoods, priors, indices, include_original)
    sums = [0.0 for _ in chain.priors]
    for _ in range(steps):
        chain.refresh(rng, refresh_size)
        for j, probability in enumerate(chain.probabilities(power)):
            sums[j] += float(probability)
    return [total / steps for total in sums]


def parse_power(value):
    if value == "winner":
        return None
    try:
        power = int(value)
    except ValueError:
        raise argparse.ArgumentTypeError("use 'winner' or a nonnegative integer") from None
    if power < 0:
        raise argparse.ArgumentTypeError("use 'winner' or a nonnegative integer")
    return power


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="JSON with likelihoods and optional priors")
    parser.add_argument("--bootstrap-size", type=int)
    parser.add_argument("--refresh", type=int, default=1)
    parser.add_argument("--steps", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--power", type=parse_power, default=1)
    parser.add_argument("--include-original", action="store_true")
    args = parser.parse_args()
    data = json.loads(args.table.read_text(), parse_float=Fraction)
    likelihoods = data["likelihoods"]
    if not likelihoods or not likelihoods[0]:
        parser.error("provide at least one candidate and one site")
    priors = data.get("priors", [1] * len(likelihoods))
    m = len(likelihoods[0]) if args.bootstrap_size is None else args.bootstrap_size
    try:
        result = estimate(likelihoods, priors, m, args.refresh, args.steps,
                          args.seed, args.power, args.include_original)
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
