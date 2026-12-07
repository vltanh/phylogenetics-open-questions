"""Evaluate analytic examples and the bounded sampling demonstration."""

from math import exp, inf, isclose, log
from random import Random

from timed import Boundary, PulseModel, draw, estimate, log_density, two_species


def main():
    earlier, later = two_species(0.5, 1.2), two_species(1.75, 1.2)
    # Two samples from the same hybrid population independently choose parents.
    network = PulseModel((0, 0), ((1.0,), (1.5, 2.0), (0.8,)), (
        Boundary(1.0, (((0, 0.25), (1, 0.75)),)),
        Boundary(2.0, (((0, 1.0),), ((0, 1.0),))),
    ))
    star = PulseModel((0, 0, 0), ((2.0,),))
    for i in range(1, 200):
        t = i / 31
        for model, split in ((earlier, 0.5), (later, 1.75)):
            value = log_density(model, ((t, 1, 2),))
            if t < split:
                assert value == -inf
            else:
                assert isclose(value, log(1.2) - 1.2 * (t - split), rel_tol=1e-12)
        density = exp(log_density(network, ((t, 1, 2),)))
        if t < 1:
            target = exp(-t)
        elif t < 2:
            target = exp(-1) * (
                0.25**2 * 1.5 * exp(-1.5 * (t - 1))
                + 0.75**2 * 2 * exp(-2 * (t - 1))
            )
        else:
            survival = exp(-1) * (
                0.25**2 * exp(-1.5) + 0.75**2 * exp(-2) + 2 * 0.25 * 0.75
            )
            target = survival * 0.8 * exp(-0.8 * (t - 2))
        assert isclose(density, target, rel_tol=1e-12)
        assert isclose(
            log_density(star, ((t, 1, 2), (t + 0.5, 3, 4))),
            2 * log(2) - 6 * t - 1,
            rel_tol=1e-12,
        )
    rng = Random(20261203)
    n = 20000
    h_est, j_est = estimate(earlier, later, n, rng)
    survival = exp(-1.2 * (1.75 - 0.5))
    h_exact = 1 - survival**0.5
    j_exact = (
        (1 - survival) * log(2)
        + survival * log(2 * survival / (1 + survival))
        + log(2 / (1 + survival))
    ) / 2
    limit = (log(400) / (2 * n))**0.5
    assert abs(h_est - h_exact) < limit
    assert abs(j_est - j_exact) < log(2) * limit
    for _ in range(100):
        assert isfinite_density(network, draw(network, rng))
    print("796 density comparisons and support checks, 100 sampled pulse genealogies")
    print(f"Two-species H² {h_est:.6f} (exact {h_exact:.6f})")
    print(f"Two-species JS {j_est:.6f} (exact {j_exact:.6f})")


def isfinite_density(model, genealogy):
    return log_density(model, genealogy) > -inf


if __name__ == "__main__":
    main()
