# Verification

Run `python checks/verify.py` from the package root and compare its output with [results.json](checks/results.json). It checks empirical moment roots and their brackets, zero-root conventions, the global normalized-log bound, paired multiplier draws and the exact rational moments of the source exponential example. A seeded Gaussian replay checks the expected coefficients empirically. The checks use synthetic data and the Python standard library.

Run `python checks/build_archive.py` to regenerate the standalone archive and checksum. The manuscript PDF was rendered with Tectonic.

The pinned Lean draft contains nine unfinished proofs in each of Challenge and Solution. The targets cover the sample log bound, upcrossing envelope, influence algebra, finite maximum, mean correction and exact exponential constants. The manuscript supplies the Cramér-root expansion, bootstrap CLT, moment convergence and quantile argument. The Lean draft uses their algebraic consequences and leaves the stochastic limit theory in the manuscript. There are no unfinished definitions. Lean and Comparator compilation, elaboration and axiom auditing are deferred.
