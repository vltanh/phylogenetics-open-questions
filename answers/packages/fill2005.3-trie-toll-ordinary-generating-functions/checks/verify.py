"""Check the finite mean recurrence and the radial/coefficient profiles."""
import cmath
import math
from fractions import Fraction


def quadratic_recurrence(probabilities, maximum):
    """Solve the recurrence independently in rational arithmetic."""
    means = [Fraction(0), Fraction(0)]
    for n in range(2, maximum + 1):
        weighted_children = sum(
            math.comb(n, j) * p**j * (1 - p) ** (n - j) * means[j]
            for p in probabilities for j in range(2, n)
        )
        means.append((n*n + weighted_children) / (1 - sum(p**n for p in probabilities)))
    return means


def poisson_log(x):
    # At large x the Poisson log expectation differs from log(x) by O(1/x).
    if x > 512:
        return math.log(x) - 1 / (2*x) - 5 / (12*x*x)
    term = math.exp(-x)
    total = 0.0
    for k in range(1, max(72, int(x + 10*math.sqrt(x))) + 1):
        term *= x/k
        if k >= 2:
            total += term * math.log(k)
    return total


def occupancy_toll(x, geometric):
    if geometric:
        ratio = x/(1 + x)
        # A threshold toll has exact geometric and Poisson expectations.
        return ratio**2
    return -math.expm1(-x) - x*math.exp(-x)


def profile(t, d, transformed_toll):
    return sum(
        (lambda x: transformed_toll(x)/x)(math.exp(t - k*d))
        for k in range(-13, 14)
    )


def simpson(function, lo, hi, count):
    step = (hi-lo)/count
    return step/3 * (
        function(lo) + function(hi)
        + 4*sum(function(lo+j*step) for j in range(1, count, 2))
        + 2*sum(function(lo+j*step) for j in range(2, count, 2))
    )


def main():
    for probabilities in [(Fraction(1, 2), Fraction(1, 2)),
                          (Fraction(1, 2), Fraction(1, 3), Fraction(1, 6))]:
        means = quadratic_recurrence(probabilities, 12)
        second = 1 - sum(p**2 for p in probabilities)
        first = 1 - sum(p**3 for p in probabilities)
        fourth = 1 - sum(p**4 for p in probabilities)
        for n in range(2, 13):
            # The finite-difference coefficients of n² with the singleton
            # toll set to zero are 4 at degree two and (-1)^j j thereafter.
            direct = 4*math.comb(n, 2)/second
            direct += sum(
                (-1)**j * j * math.comb(n, j) / (1 - sum(p**j for p in probabilities))
                for j in range(3, n + 1)
            )
            assert means[n] == direct, (probabilities, n, means[n], direct)
        assert means[4] == 24/second - 12/first + 4/fourth

    # A uniform 64-letter source has d=H=log(64), so the ratio d/H is one.
    d = math.log(64)
    omega = 2*math.pi/d
    fixed = lambda t: profile(t, d, lambda x: occupancy_toll(x, False))
    radial = lambda t: profile(t, d, lambda x: occupancy_toll(x, True))
    fourier = lambda fun: simpson(lambda t: fun(t)*cmath.exp(-1j*omega*t), 0, d, 800)/d
    gamma = simpson(lambda x: x*cmath.exp(1j*omega*math.log(x)-x) if x else 0, 0, 40, 16000)
    assert abs(simpson(fixed, 0, d, 800) - 1) < 1e-7
    assert abs(simpson(radial, 0, d, 800) - 1) < 1e-7
    assert abs(fourier(radial) - gamma*fourier(fixed)) < 2e-7
    assert abs(profile(0.3, d, poisson_log) - profile(0.3+d, d, poisson_log)) < 1e-12
    print("22 exact quadratic means and periodic-profile and Fourier checks passed.")


if __name__ == "__main__":
    main()
