# Computational checks

[Verification](../VERIFICATION.md) gives the commands. Taxon i uses mask 2^i, starting at zero. Merger lists run backwards in time. All coefficients and comparisons in the finite tests use rational arithmetic.

[verify.py](verify.py) enumerates the current gene blocks and species populations to obtain the transition rates. It checks the explicit likelihood polynomials, coefficient normalization, exact gain, lower-bound Bernstein identities and boundary factorization. Its optional `--full-ctmc` mode propagates all merger prefixes simultaneously with sparse matrix exponentials. The generator has one unit transition per eligible pair. Every resulting probability at the witness is compared with the finite formula at absolute tolerance 10^−12.

[classification.py](classification.py) computes the distribution for each labeled species ranking and compares both orientations of every pair via the tensor Bernstein test of degree (1,3,6). The surviving reciprocal pairs must equal the entire simultaneous permutation orbit of the witness. The program checks the probability polynomials for each survivor and uniqueness of the partner. It tests the first-coordinate threshold and constructive terminal criterion on a rational grid. The [formal interval proof](../lean/RankedForests/Intervals.lean) holds over the full continuum.
