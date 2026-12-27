"""Exact three-species topology inference with internal branch priors."""
from fractions import Fraction
from math import comb, factorial, prod

ZERO = Fraction(0)
ONE = Fraction(1)
UNIFORM = (Fraction(1, 3),) * 3


def site_probabilities(true, survival):
    return tuple(1 - 2 * survival / 3 if i == true else survival / 3 for i in range(3))


def likelihood(n, count, survival):
    return (1 - 2 * survival / 3) ** count * (survival / 3) ** (n - count)


def rising(a, n):
    return prod(range(a, a + n))


def beta_shift(a, b, i, j):
    """B(a+i,b+j)/B(a,b) for positive integer beta shapes."""
    return Fraction(rising(a, i) * rising(b, j), rising(a + b, i + j))


def mixture_terms(n, count, a, b):
    """Unnormalized beta posterior components, with strictly positive weights."""
    i, h = n - count, count
    weight = beta_shift(a, b, i, h) / (3 ** i)
    for j in range(count + 1):
        yield weight, a + i + j, b + h - j
        if j < count:
            weight *= Fraction((count - j) * (a + i + j),
                               3 * (j + 1) * (b + h - j - 1))


def beta_likelihood(n, count, a, b):
    return sum(weight for weight, _, _ in mixture_terms(n, count, a, b))


def beta_branch_means(n, count, a, b):
    """Posterior mean survival and mean length -log(survival), for known topology."""
    def harmonic_between(i, j):
        return sum((Fraction(1, k) for k in range(i, j)), ZERO)

    terms = list(mixture_terms(n, count, a, b))
    normalizer = sum(weight for weight, _, _ in terms)
    survival = sum(w * Fraction(i, i + j) for w, i, j in terms) / normalizer
    length = sum(w * harmonic_between(i, i + j) for w, i, j in terms) / normalizer
    return survival, length


def atom_likelihood(n, count, prior):
    return sum(p * likelihood(n, count, x) for x, p in prior)


def map_trees(scores):
    return tuple(i for i, s in enumerate(scores) if s == max(scores))


def scores_for_counts(counts, topology_prior, branch_priors):
    """Likelihood varies with each topology's homologous count."""
    n = sum(counts)
    return tuple(p * beta_likelihood(n, c, *beta) for p, c, beta in
                 zip(topology_prior, counts, branch_priors))


def robust_winners(counts, priors, bounds):
    """MAP under all shared internal-branch priors supported in [lo, hi]."""
    lo, hi = bounds
    thresholds = (3 / hi - 2, 3 / lo - 2)
    return tuple(i for i, mu in enumerate(priors) if all(
        mu * min(t ** (counts[i] - counts[j]) for t in thresholds) >= priors[j]
        for j in range(3)
    ))


def multinomial(counts, probabilities):
    multiplicity = factorial(sum(counts)) // prod(factorial(x) for x in counts)
    return multiplicity * prod(p ** c for p, c in zip(probabilities, counts))


def map_accuracy(n, true, survival, rule):
    """Exact probability the uniformly tie-broken rule outputs true."""
    p = site_probabilities(true, survival)
    total = ZERO
    for i in range(n + 1):
        for j in range(n - i + 1):
            counts = (i, j, n - i - j)
            winners = rule(counts)
            if true in winners:
                total += multinomial(counts, p) / len(winners)
    return total


def count_accuracy(n, survival):
    """O(n^2) binomial expression for the shared-prior, uniform-tree MAP."""
    q = 1 - 2 * survival / 3
    result = ZERO
    for concordant in range(n + 1):
        rest = n - concordant
        tied_correct_probability = ZERO
        for other in range(rest + 1):
            counts = (concordant, other, rest - other)
            winners = map_trees(counts)
            if 0 in winners:
                tied_correct_probability += Fraction(comb(rest, other), 2 ** rest * len(winners))
        result += comb(n, concordant) * q ** concordant * (1 - q) ** rest * tied_correct_probability
    return result
