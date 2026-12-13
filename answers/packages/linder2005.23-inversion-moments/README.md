# Length-specific inversion exposures

This package addresses `linder2005.23` for inversion-only circular signed orders with a fixed set of distinct markers. Each inversion length has a uniform start distribution, but rates may differ by length and edge. The estimator needs a maximum length and two observed orders. It estimates the expected event count per start position for each length. Normalization by the number of marker positions makes these exposures additive along every tree path.

Use `estimate(first, second, max_length)` from `src/exposure.py`. The implementation uses floating-point arithmetic and raises an error when the small linear system is numerically ill-conditioned. The confidence result in the paper assumes moments stay above the log floor. Run `python -B checks/verify.py` for direct finite-event and synthetic quartet checks.

TeX, PDF, draft Lean statements, and a pinned standalone Palomar source package are included. Three Lean proofs remain unfinished, and Lean and Comparator execution were deferred.
