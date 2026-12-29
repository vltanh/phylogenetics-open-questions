# Formalization scope and theorem correspondence

The manuscript proves its main geometric and statistical results mathematically. The pinned Lean build, local axiom audit and default-kernel Comparator passed all 24 targets. The formalization covers the literal moment-minimization polynomial, center-ray uniqueness, coordinate gain/loss algebra, optimal finite-rank gain-selection implication, nestedness, deterministic stability inequalities, and the exact critical rational witness.

## Excluded bridges, explicitly not hidden as Lean axioms

- The metric-spider quotient, completeness, CAT(0) product, metric projection and Euclidean flat isometry are proved in the manuscript but not constructed as Lean typeclass instances. Scalar `pairLoss` is the mathematically evaluated projection formula.
- Finite sorting, actual list-of-observations to moment extraction, exact Python implementation cost and bit complexity are not proved as executable refinements.
- Population iid Hoeffding concentration, a uniform union bound, the binomial central limit theorem, and asymptotic two-atom transport are standard results used in the paper, not mechanized in this Lean project.
- The full high-probability sample theorem is given in the paper. The Lean layer supplies explicit deterministic algebra and error comparisons, not a renamed high-probability theorem whose hypotheses already assume the desired conclusion.

No custom axioms or admitted proofs occur in the development files or Palomar Solution. The independent Challenge deliberately contains placeholders. The local axiom audit reported only standard Lean axioms. NanoDa replay is pending.
