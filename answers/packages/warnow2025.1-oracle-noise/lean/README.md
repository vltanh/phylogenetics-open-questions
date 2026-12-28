# Noisy SNP reconstruction

Lean proves the exact quartet law, least cap, mass equality, finite-branch total variation, randomized testing bounds, frequency filter, two-change union bound given pair bounds, contrast inequalities and consistency of decisions from finitely many polynomial signs. The manuscript gives the graph and sequential exposure arguments, uses real quantifier elimination to construct the tests and applies the published clean reconstruction results. The rational examples run separately.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [proof map](../README.md) relates the library to the manuscript. [Challenge](palomar/SnpOracleNoise/Challenge.lean) lists comparison targets. [Solution](palomar/SnpOracleNoise/Solution.lean) imports the implementation independently.
