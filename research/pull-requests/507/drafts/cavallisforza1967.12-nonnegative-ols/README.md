# A global nonnegative OLS phylogeny theorem

**Question:** cavallisforza1967.12 (1967). **Status: Claimed (mathematical proof); formal draft, uncompiled.**

For every metric on n≥3 taxa, exhaustive topology search rejecting negative unconstrained OLS edge lengths attains the global nonnegative least-squares optimum. Every global optimum of the relaxation that allows signed pendant lengths has this property on every binary refinement after zero internal edges are contracted. Factorable positive weights also work. For nonmetric dissimilarities there are counterexamples for every n≥3; the signed global optimum may be strictly better even on a strict metric.

- [Manuscript](docs/paper.md): complete mathematical proof, distinctions and prior work.
- [Prior work audit](PRIOR_WORK.md).
- [Lean algebra and finite-matrix refinement model](lean/NonnegativeOLS/Main.lean).
- [Palomar Challenge](lean/palomar/NonnegativeOLS/Challenge.lean), [Solution](lean/palomar/NonnegativeOLS/Solution.lean), comparator and metadata.
- [Independent exact examples / numerical sanity check](checks/verify.py).

Formal boundary: the graph-to-matrix refinement and attainment lemmas are proved in the paper but supplied as explicit hypotheses of the abstract Lean main statement. No compilation or kernel verification was performed. Palomar scaffolding follows the Fischer reference; the actual graph instantiation and build/comparator checks must be completed before a formal submission. No claim of publication priority or independent human verification.

Reproduce: `python3 checks/verify.py`; then `cd lean; lake exe cache get; lake build`; see the comparator configuration. The proof does not depend on the computational checks.
