# Finite-sample ML risk crossing under the multispecies coalescent

This is a partial answer to `wascher2021.5`. For two fully specified clocklike quartets with a common JC69 channel, fully timed genealogy ML can have pointwise error arbitrarily close to one at a species tree where finite-alignment ML has error arbitrarily close to zero. At the other candidate, genealogy ML has zero error and alignment ML has error arbitrarily close to one.

The candidates depend on the prescribed finite sampling design. Nuisance-profiled ML and fixed-parameter asymptotic risk comparisons fall outside this construction.

## Construction and exact result

Compare the known-parameter quartet candidates `((A,B),(C,D))` and `((A,C),(B,D))`. In the younger candidate, both cherries have age `T−η` and the root has age `T`. In the older candidate all those ages increase by `Δ≥η`. Every ancestral pair coalesces at the same positive rate `λ`. The observed genealogies include their ranked mergers and every coalescence time.

For `m` independent genealogies the exact ML error at the younger candidate is `p^m`, where

\[
p=\frac15e^{3\lambda\eta-6\lambda\Delta}
 +\frac13e^{\lambda\eta-6\lambda\Delta}
 +\frac7{15}e^{-2\lambda\eta-6\lambda\Delta}.
\]

The older genealogy support is contained in the younger support, and the older density strictly wins everywhere on that support. This yields exact genealogy risk vector `(p^m, 0)`.

Use the common JC69 channel `Pν(t)=exp(−νt)I+(1−exp(−νt))J/4`. For arbitrary positive locus lengths `k₁,…,kₘ` and `S=Σkᵢ`, let

\[
\lambda=T=1,\qquad \eta=\Delta=\frac{\varepsilon}{16m},
\qquad \nu=\frac{3\varepsilon}{46S},\qquad 0<\varepsilon<1.
\]

Every branch length and rate is strictly positive. At the younger candidate, genealogy ML error exceeds `1−ε`, and alignment ML error is at most `ε/2`. At the older candidate, genealogy ML error is zero, while alignment ML error exceeds `1−ε`.

The sequence argument keeps the dependence among sites sharing a genealogy. A direct 16-term pruning calculation gives a positive polynomial for quartet agreement. Adding `Δ` to all pendant gene edges strictly decreases the likelihood of every specified alignment whose columns are constant. Such alignments become arbitrarily probable as `ν` decreases. The calculation handles every fixed finite vector of locus lengths, rather than only a one-site illustration.

Genealogy data permit simulation of the same sequence channel, so the optimal average error under a uniform prior cannot increase. In an equivariant transitive family of identical-date candidates, symmetry makes the pointwise risks constant within each experiment and yields the corresponding pointwise ordering.

## Deliverables

| File or directory | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf) | Complete draft paper |
| [docs/paper.tex](docs/paper.tex) | Editable source, proofs, primary references, and scope table |
| [docs/FORMAL_SCOPE.md](docs/FORMAL_SCOPE.md) | Exact paper-to-Lean map and stochastic-model boundary |
| [lean/PointwiseML](lean/PointwiseML) | Fully supplied analytic and decision-theoretic proof source |
| [lean/palomar/PointwiseML](lean/palomar/PointwiseML) | Independent Challenge, Solution, Comparator config and v0.4 metadata |
| [checks/verify.py](checks/verify.py) | Rational pruning and genealogy-history checks, symbolic ODE check, independent full site-pattern calculation |
| [checks/independent_msc_support.py](checks/independent_msc_support.py) | Independent labeled-partition CTMC support calculation |
| [SUBMISSION.md](SUBMISSION.md) | Standalone archive and verification commands |

## Verification

The pinned Lean library and Solution build. Comparator matches the Challenge against the Solution, and Lean, NanoDa and verified Con-Ron accept the proofs. The project audit checks the axioms of the library and Solution.

Lean verifies the literal pruning and retention formulas, integrated hazard and density ratios, killed-chain ODE, closed-form support mass and conditional risk-bound arithmetic. The manuscript supplies the graph-to-MSC interpretation and establishes the sequence-risk hypotheses of the final arithmetic theorems.

The exact checkers test rational pruning, ranked-history exposures, symbolic ODE identities and finite parameter certificates. The numerical checkers compute support probabilities and single-site likelihoods with a full process on labeled partitions. They use `numpy`, `scipy` and `sympy`.

```sh
python checks/verify.py
python checks/independent_msc_support.py
python lean/scripts/sync_targets.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/PointwiseML/comparator.json
```

The toolchain is Lean `v4.37.0-rc1` and the Mathlib commit is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The-Anh Vu-Le directed the research.
