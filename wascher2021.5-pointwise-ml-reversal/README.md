# Finite-sample ML risk crossing under the multispecies coalescent

**Status: Partial.** The fixed-candidate finite-sample comparison is resolved by the supplied risk-crossing construction; the original nuisance-profiled comparison remains open here. See [STATUS.md](STATUS.md).

**Question:** `wascher2021.5` — direct sequence-based species-tree inference.

**Result:** a partial answer for a precise fixed-candidate formulation. Fully timed gene trees can give ML a pointwise error arbitrarily close to one at a species tree where ML from a finite multilocus alignment has error arbitrarily close to zero. Both experiments use the genuine MSC and the same JC69 substitution channel. At the other candidate, the risks reverse: genealogy ML has zero error and alignment ML has error arbitrarily close to one.

**The unrestricted problem with independently fitted divergence dates and population sizes remains open here.** The result is finite-sample, with parameters selected for the prescribed sample design; it does not establish a reversed fixed-parameter asymptotic error exponent.

## Construction and exact result

Compare the known-parameter quartet candidates `((A,B),(C,D))` and `((A,C),(B,D))`. In the younger candidate, both cherries have age `T−η` and the root has age `T`. In the older candidate all those ages increase by `Δ≥η`. Every ancestral pair coalesces at the same positive rate `λ`. The observed genealogies include their ranked mergers and every coalescence time.

For `m` independent genealogies the exact ML error at the younger candidate is `p^m`, where

\[
p=\frac15e^{3\lambda\eta-6\lambda\Delta}
 +\frac13e^{\lambda\eta-6\lambda\Delta}
 +\frac7{15}e^{-2\lambda\eta-6\lambda\Delta}.
\]

The older genealogy support is contained in the younger support, and the older density strictly wins everywhere on that support. This yields exact genealogy risk vector `(p^m, 0)`.

Now use the common JC69 channel `Pν(t)=exp(−νt)I+(1−exp(−νt))J/4`. For arbitrary positive locus lengths `k₁,…,kₘ` and `S=Σkᵢ`, let

\[
\lambda=T=1,\qquad \eta=\Delta=\frac{\varepsilon}{16m},
\qquad \nu=\frac{3\varepsilon}{46S},\qquad 0<\varepsilon<1.
\]

Every branch length and rate is strictly positive. At the younger candidate, genealogy ML error exceeds `1−ε`, and alignment ML error is at most `ε/2`. At the older candidate, genealogy ML error is zero, while alignment ML error exceeds `1−ε`.

The sequence argument keeps the dependence among sites sharing a genealogy. A direct 16-term pruning calculation gives a positive polynomial for quartet agreement. Adding `Δ` to all pendant gene edges strictly decreases the likelihood of every specified alignment whose columns are constant. Such alignments become arbitrarily probable as `ν` decreases. The calculation handles every fixed finite vector of locus lengths, rather than only a one-site illustration.

This does not contradict Blackwell's comparison of experiments: genealogy data permit simulation of the sequence channel, so the optimal average risk cannot increase. The pointwise risks need not move in the same direction. For a transitive family of relabeled candidates with identical known nuisance parameters and equivariant tie breaking, symmetry converts that standard average comparison into pointwise dominance. That standard observation is credited as background.

## Deliverables

| File or directory | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf) | Complete draft paper |
| [docs/paper.tex](docs/paper.tex) | Editable source, proofs, primary references, and scope table |
| [docs/FORMAL_SCOPE.md](docs/FORMAL_SCOPE.md) | Exact paper-to-Lean map and stochastic-model boundary |
| [lean/PointwiseML](lean/PointwiseML) | Fully supplied analytic and decision-theoretic proof source |
| [lean/palomar/PointwiseML](lean/palomar/PointwiseML) | Independent Challenge, Solution, Comparator config and v0.4 metadata |
| [checks/verify.py](checks/verify.py) | Rational pruning and genealogy-history checks, symbolic ODE check, independent full site-pattern calculation |
| [checks/independent_msc_support.py](checks/independent_msc_support.py) | Coordinator's independent labeled-partition CTMC support calculation |
| [SUBMISSION.md](SUBMISSION.md) | Palomar preparation and remaining validation steps |

## Verification status

The Lean library and Solution contain no `sorry`, `admit`, or custom `axiom`. They were reviewed against the pinned Mathlib source. **Lean was not compiled; kernel validation, actual axiom dependency inspection, Comparator, NanoDa, and Palomar submission have not been run.** The Challenge has 48 intentional target holes; these are independently stated problems, not missing proofs in the supplied Solution.

The formal source proves the literal pruning sum identity, strict contraction, actual-edge retention bound, integrated coalescent hazard differences, density ratios, killed-chain equations and their uniqueness, exponential tail calculation, closed-form support mass, generic event-to-risk bridges, strict integration and finite-locus product bounds, and the explicit parameter inequalities. It does not construct a graph-based MSC probability space. The standard MSC interpretation and the full tree-to-sequence semantics are stated explicitly in the paper and scope ledger. The final arithmetic declaration takes the sequence-risk bound as an explicit input already established by the preceding analytic argument.

Checks performed:

- 243 exact rational pruning cases, including contraction and positive powers.
- 540 exact ranked-history/timing cases from all 18 quartet ranked merger histories; 108 compatible cases check the exact hazard gap.
- Three symbolic killed-chain forward equations and their initial values.
- Nine rational parameter certificates, covering one to 100 loci and up to one million total sites.
- A separate 15-state labeled-partition CTMC check of 54 compatible-support probabilities and 162 multilocus powers; maximum reported numerical discrepancy below `9×10⁻¹⁶`.
- Three supplementary full MSC–JC69 experiments, each evaluating all 256 site-pattern probabilities by a partition/Fourier calculation.
- Source synchronization of 48 independent target statements and copied definitions.

For the one-site illustration with `ε=0.1`, the independent calculation gives genealogy ML error `0.9632697471` and sequence ML error `0.0348656296`. Numerical calculations are supplementary; the theorem uses explicit inequalities.

Run from this directory:

```sh
python checks/verify.py
python checks/independent_msc_support.py
python lean/scripts/sync_targets.py --check
```

The numerical and symbolic checkers use `numpy`, `scipy`, and `sympy`. Metadata validation additionally uses `PyYAML` and `jsonschema`. The paper builds with `pdflatex`; no Lean command is needed to reproduce these source-level checks.

The packaging follows `fischer2025-perfect.3-fixing-taxon-extremum`. The toolchain is Lean `v4.37.0-rc1`; the Mathlib commit is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. No proof dependency on previously worked questions is introduced.
