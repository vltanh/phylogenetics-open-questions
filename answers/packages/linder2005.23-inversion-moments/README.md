# Length-specific inversion exposures

This package addresses `linder2005.23` for inversion-only circular signed orders with a fixed set of distinct markers. Each inversion length has a uniform start distribution, but rates may differ by length and edge. The estimator needs a maximum length and two observed orders. It estimates the expected event count per start position for each length. Normalization by the number of marker positions makes these exposures additive along every tree path.

Use `estimate(first, second, max_length)` from `src/exposure.py`. The implementation uses floating-point arithmetic and raises an error when the small linear system is numerically ill-conditioned. The confidence result in the paper assumes moments stay above the log floor. Run `python -B checks/verify.py` for direct finite-event and synthetic quartet checks.

A zero sign sum is resolved by matching the signs of the marker with the least absolute label. Rotations and independent changes of reading direction therefore preserve the estimated exposures.

Lean proves the uniform interval average, invertibility at distinct cosines, and identification from exact moments. The logarithmic stability bound takes a left inverse with bounded row sums and a bound on the aligned moment errors. The Poisson model, concentration and topology guarantees are manuscript arguments.
