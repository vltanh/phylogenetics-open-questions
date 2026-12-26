"""Exact conditioning and finite numerical checks for the low-ILS extension."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, exp, expm1, log1p, prod, sqrt
from random import Random
import json


@cache
def death_polynomial(start, end):
    """Coefficients in z = exp(-t), grouped by the Kingman exit rates."""
    if start == end:
        return {comb(start, 2): F(1)}
    rate = comb(end, 2)
    result = {rate: F(0)}
    for faster, amount in death_polynomial(start, end + 1).items():
        contribution = comb(end + 1, 2) * amount / (faster - rate)
        result[rate] += contribution
        result[faster] = -contribution
    return result


def death_probability(start, end, decay):
    return sum(coefficient * decay ** degree for degree, coefficient in death_polynomial(start, end).items())


def joint_constraints(locus, branches):
    """Likelihood of the joint daughter bounds in the unconditioned MSC."""
    def recurse(node, path):
        if node is None:
            return {1: F(1)}
        left = ascend(node[0], path + (0,))
        right = ascend(node[1], path + (1,))
        result = {}
        for a, pa in left.items():
            for b, pb in right.items():
                result[a + b] = result.get(a + b, F(0)) + pa * pb
        return result

    def ascend(node, path):
        counts = recurse(node, path)
        decay, bounded = branches[path]
        result = {}
        for source, base in counts.items():
            for target in range(1, (1 if bounded else source) + 1):
                probability = base * death_probability(source, target, decay)
                result[target] = result.get(target, F(0)) + probability
        return result

    return sum(recurse(locus, ()).values())


@cache
def trees(n):
    if n == 1:
        return (None,)
    return tuple((a, b) for sizes in range(1, n)
                 for a in trees(sizes) for b in trees(n - sizes))


def edges(tree, path=()):
    if tree is None:
        return
    for side, child in enumerate(tree):
        child_path = path + (side,)
        yield child_path, child is not None
        yield from edges(child, child_path)


def pure_birth_locus(species, time, rate, rng):
    """Generate a rooted locus tree with lengths at exact continuous event times."""
    target, daughters = species
    waiting = rng.expovariate(rate)
    if time + waiting < target:
        start = time + waiting
        left = pure_birth_locus(species, start, rate, rng)
        right = pure_birth_locus(species, start, rate, rng)
        return start - time, (left, right)
    if daughters:
        return target - time, tuple(pure_birth_locus(child, target, rate, rng) for child in daughters)
    return target - time, ()


def locus_statistics(locus, rate):
    length, daughters = locus
    if not daughters:
        return 1, 0.0
    size, bound = zip(*(locus_statistics(child, rate) for child in daughters))
    return sum(size), exp(-length * rate) + sum(bound)


def simulated_error(species, dup, generations, replicates):
    rng = Random(541)
    errors = {rate: 0.0 for rate in generations}
    birth_families, leaves = 0, 0
    for _ in range(replicates):
        locus = 0.0, tuple(pure_birth_locus(child, 0, dup, rng) for child in species[1])
        for rate in generations:
            count_and_bound = [locus_statistics(child, rate) for child in locus[1]]
            count = sum(s for s, _ in count_and_bound)
            error = min(1, sum(bound for _, bound in count_and_bound))
            errors[rate] += (count + 1) * error
        leaves += count
        birth_families += count > 4
    return {"replicates": replicates, "mean_terminal_copies": leaves / replicates,
            "families_with_births": birth_families,
            "weighted_union_estimates": {rate: error / replicates for rate, error in errors.items()}}


def expected_gap_decay(duration, duplication, coal_rate):
    rate = 2 * duplication
    combined = rate + coal_rate
    mass = -expm1(-combined * duration)
    return (
        exp(-combined * duration) + 2 * rate * mass / combined
        + rate ** 2 * (duration / combined - mass / combined ** 2)
    )


def explicit_certificate(paths, total, duplication, loss):
    n = len(paths)
    height = max(sum(path) for path in paths)
    first = sum(exp(duplication * sum(path)) for path in paths)
    second = 2 * n ** 2 * exp(2 * duplication * height)
    small_rate_ceiling = log1p(1 / n) / (total + height)
    available = 1 - loss * height * (first + second)
    assert available > 0
    assert duplication > small_rate_ceiling

    def error(coal_rate):
        edge_bound = sum(
            exp(duplication * sum(path))
            * sum(expected_gap_decay(t, duplication, coal_rate) for t in path)
            for path in paths
        )
        return sqrt((second + 2 * first + 1) * edge_bound)

    coal_rate = 1
    while error(coal_rate) >= available / 2:
        coal_rate *= 2
    return {"lambda": duplication, "mu": loss, "coalescent_rate": coal_rate,
            "margin_lower_bound": available - error(coal_rate),
            "small_rate_ceiling": small_rate_ceiling}


def main():
    distributions = 0
    for start, z in product(range(1, 10), (F(0), F(1, 4), F(1, 2), F(4, 5), F(1))):
        probabilities = [death_probability(start, end, z) for end in range(1, start + 1)]
        assert sum(probabilities) == 1 and min(probabilities) >= 0
        assert death_probability(2, 1, z) == 1 - z
        distributions += 1
    conditioning = 0
    for n in range(2, 7):
        for tree in trees(n):
            structure = list(edges(tree))
            internal = [path for path, is_internal in structure if is_internal]
            masks = product((False, True), repeat=len(internal))
            for active in masks:
                bounded = dict(zip(internal, active))
                branches = {path: (F(1 + (index % 4), 5), bounded.get(path, False))
                            for index, (path, _) in enumerate(structure)}
                no_sort_probability = prod(1 - branches[path][0] for path in internal)
                denominator = joint_constraints(tree, branches)
                assert 0 < no_sort_probability <= denominator <= 1
                assert no_sort_probability / denominator >= no_sort_probability
                if all(active):
                    assert no_sort_probability == denominator
                conditioning += 1
    species = (0, ((1, ((2, ()), (2, ()))), (1, ((2, ()), (2, ())))))
    example = explicit_certificate(((1, 1),) * 4, 6, 0.2, 0.001)
    assert expected_gap_decay(2, 0, 1) == exp(-2)
    simulation = simulated_error(species, 0.2, (1, 4, 16, 64, 256), 3000)
    errors = list(simulation["weighted_union_estimates"].values())
    assert all(a > b for a, b in zip(errors, errors[1:]))
    print(json.dumps({"exact_death_distributions": distributions,
                      "exact_joint_daughter_constraints": conditioning,
                      "explicit_certificate": example, "simulated_pure_histories": simulation},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
