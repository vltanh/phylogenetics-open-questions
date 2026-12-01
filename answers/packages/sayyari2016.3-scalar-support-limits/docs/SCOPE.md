# Scope, established results, and remaining questions

## Source question

`questions.tsv`, row `sayyari2016.3` (2016): “Incorporate gene tree uncertainty into local posterior probabilities, for example by weighting each gene tree quartet around a branch by its SH-like support, bootstrap support or concordance.” Source location: Sayyari and Mirarab, *Limitations and Future Work*, p. 1666.

The broad practical proposal has subsequently been pursued in wASTRAL. QuCo also published the uncertainty-marginalized quartet likelihood. Accordingly this directory claims a partial theoretical advance in the information and computation required by exact local support, not completion of the original broad question or a new weighted estimator.

## Established

1. A calibrated observation model connects full gene-quartet likelihood vectors to the exact local species posterior. The finite channel construction establishes realizability under a uniform gene-topology reference prior; every positive signal has a finite positive branch length.
2. Every possible scalar report with called support in `[1/3,1]` has an explicit feasible interval of unreported alternatives. Ties are included. The actual posterior has a common product-ratio representation with factors at least one.
3. The exact conservative endpoint is a closed product formula. A coordinate-affinity argument proves the optimistic endpoint is attained at a vertex, gives a finite certificate for every real threshold, and identifies the exact upper endpoint with a minimum complementary subset-product sum.
4. Attainment of the universal optimistic bound is equivalent to equal-product partition.
5. A constructive reduction realizes arbitrary positive integer factors as legitimate high-support scalar data. Every locus calls the same topology, supports can all exceed any fixed cutoff below one, and the signal is known in each instance. The rational threshold and nonsquare NO-instance handling prove ordinary NP-completeness via a cited source problem.
6. An exact rational meet-in-the-middle solver returns both sharp bounds and attaining likelihood-vector completions. Full-vector evaluation and the conservative bound require only linear arithmetic work.

The reduction fixes a high-support cutoff but allows the known branch parameter to vary with the instance. It makes no strong-NP-hardness or approximation-hardness claim. The absolute uncertainty interval can be small when all called supports are large. The paper's NP and runtime deductions are conventional arguments built on the explicit formalized algebraic reduction and finite-certificate result; Lean complexity-class semantics are outside scope.

## Remaining open

- Which practical support procedures provide normalized likelihood vectors or defensible uncertainty sets for them? Bootstrap and SH-like values cannot simply be assumed to have the calibrated posterior meaning.
- Exact guarantees for the particular weighted localPP normalization implemented in wASTRAL.
- Multiple dependent quartets at one locus and general collections of loci with differing called topologies.
- Unknown branch length and integrating a branch-length prior jointly with gene-tree uncertainty.
- Hardness with a single fixed signal, useful approximation schemes, and parameterized algorithms beyond the supplied exact solver.
- Observation kernels with continuous gene-tree parameters and the unrestricted MSC sequence model.

## Novelty limit

The literature screen found prior weighted estimators, full-vector marginalization and general Bayesian mixture machinery. Those ingredients are treated as background. The claimed new core is the complete sharp scalar-information interval for common called topology, the finite completion theorem, and the explicit high-support Product Partition embedding. Absence of a duplicate in the searched literature is not a guarantee of priority. Independent expert novelty review is still needed.
