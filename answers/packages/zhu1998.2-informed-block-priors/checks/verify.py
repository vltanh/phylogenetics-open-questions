"""Independent count-trajectory enumeration and exact decision risks."""
from fractions import Fraction
from itertools import product
from random import Random

from informed_block_priors import exact_risks, predictive_prior, predictive_prior_known_blocks


def direct_predictive(alpha, observations):
    """Sum each training-label assignment by sequential Dirichlet prediction."""
    d = len(alpha)
    denominator = Fraction(0)
    numerators = [Fraction(0)] * d
    for assignment in product(range(d), repeat=len(observations)):
        counts = list(alpha)
        weight = Fraction(1)
        for row, label in zip(observations, assignment):
            weight *= row[label] * counts[label] / sum(counts)
            counts[label] += 1
        denominator += weight
        for label, count in enumerate(counts):
            numerators[label] += weight * count / sum(counts)
    return tuple(value / denominator for value in numerators)


def main():
    rng = Random(19982)
    for _ in range(650):
        d, t = rng.randrange(1, 5), rng.randrange(6)
        alpha = [Fraction(rng.randrange(1, 6), 3) for _ in range(d)]
        dataset = []
        for _ in range(t):
            row = [Fraction(rng.randrange(5), 4) for _ in range(d)]
            if not any(row):
                row[0] = Fraction(1, 4)
            dataset.append(row)
        exact = predictive_prior(alpha, dataset)
        assert exact == direct_predictive(alpha, dataset)
        assert sum(exact) == 1
        assert all(value > 0 for value in exact)
        assert exact == predictive_prior(alpha, reversed(dataset))

    for _ in range(250):
        alpha = [[Fraction(rng.randrange(1, 4)) for _ in range(2)] for _ in range(3)]
        cases = [(rng.randrange(3), [1, Fraction(rng.randrange(3), 3)]) for _ in range(rng.randrange(7))]
        flat_cases = [
            [score if k == block else 0 for k in range(len(alpha)) for score in row]
            for block, row in cases
        ]
        assert predictive_prior_known_blocks(alpha, cases) == predictive_prior(
            [a for group in alpha for a in group], flat_cases
        )

    training = [[0, 0, 1, 0]] + [[0, 0, 0, 1]] * 3
    learned = predictive_prior([1] * 4, training)
    assert learned == (Fraction(1, 8), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2))
    uniform = (Fraction(1, 4),) * 4
    point_priors = [tuple(int(j == i) for j in range(4)) for i in range(4)]
    models = [learned, uniform, *point_priors]
    risks = [exact_risks(learned, inference) for inference in models]
    assert [r[0] for r in risks] == [Fraction(917, 1280), Fraction(3, 4), Fraction(3, 4),
                                      Fraction(3, 4), Fraction(957, 1280), Fraction(957, 1280)]
    assert [r[1] for r in risks] == [
        Fraction(6071405875621, 9723728892150),
        Fraction(5881632562054267861, 8991926037574067250),
        Fraction(9, 10), Fraction(9, 10),
        Fraction(4880393751118099, 7357848677230170),
        Fraction(277018168145889331, 415770634716570250),
    ]
    assert all(risks[0][0] < risk[0] and risks[0][1] < risk[1] for risk in risks[1:])
    print("650 soft-prior checks, 250 known-block factorizations, and six exact predictive risks passed")


if __name__ == "__main__":
    main()
