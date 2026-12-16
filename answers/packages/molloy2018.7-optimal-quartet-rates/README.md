# When faster loci improve inference of a short species quartet

[Question](../../../questions/molloy2018.7.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Sources](docs/SOURCES.md)

Replacing sufficiently conserved loci with faster ones can reduce species error despite incomplete lineage sorting and errors in estimated genes. In a balanced coalescent quartet with a binary molecular clock, this improvement holds at fixed sample size for parsimony gene estimates and a plurality species vote. Sufficiently high rates reverse the gain. In a matched simulation with shallow divergence, replacing half the conserved loci lowered species error from 59.2% to 25.1%. For independent sites the short-edge coefficient of the optimal error exponent has a unique maximizing rate that decreases with divergence time.

The experimental question asks whether faster regions can help. Matched experiments and a finite-sample comparison give a positive answer at fixed sequencing effort and show harm from saturation. The comparison uses complete, unascertained loci on a balanced species quartet with constant population size. It gives no universal marker cutoff or empirical guarantee under rate-dependent dropout.

## Matched comparisons

[Designs and estimates](checks/experiment.csv) include true gene topologies, homogeneous rates and mixtures with half the loci conserved. In the mixed designs the other loci share genealogies with the control, with site counts sampled at the specified rate. The parameter `tau` is the sister divergence time, `f` is the time from that divergence to the species root, and the instantaneous flip rate is one quarter of the displayed rate. Gene error measures disagreement with the realized gene tree. Species error measures disagreement with the species split. A positive `change` means higher species error than in the conserved control. `paired_se` is the Monte Carlo standard error of that difference.

## Verification

Lean verifies the sign-pattern identities given the moments, testing inequalities, the limiting exponent given the risk bounds, rate optimization, linked-law inequalities, conditional parsimony advantage and strict voting improvement under explicit probability hypotheses. The manuscript derives the coalescent moments, reduction to finite tests, tilted variance, exchangeable mixture, full support and limits under integration. Simulation results are checked by executable code.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Use Python with PyYAML and NumPy (2.5.5 for the seeded experiment) and the pinned Lean toolchain from the package root.

```sh
python3 checks/verify.py
python3 checks/simulate.py | diff checks/experiment.csv -
python3 checks/crosscheck.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Analytical checks](checks/verify.py) use exact rational race probabilities and numerical rate profiles. [Experiment checks](checks/crosscheck.py) enumerate binary states, minimize edge changes, test coalescent moments and recalculate paired estimates in integer loss units.

[Lean guide](lean/README.md) · [Comparator](lean/palomar/OptimalQuartetRates/comparator.json) · [Lean archive](palomar-optimal-quartet-rates.tar.gz)

Erin K. Molloy and Tandy Warnow posed the question. The-Anh Vu-Le directed the research. AI assistance covered the draft, proofs, computations and review.
