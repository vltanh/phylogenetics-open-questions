# Exact ABBA–BABA calibration and finite-locus law under diploid viability selection

**Partial — `durand2011.1` (Durand et al., 2011).** This package gives an exact solution within an explicit deterministic selection and independent-locus model. General selected genealogies, drift, and linkage remain open.

## Main results

The sister populations initially have the same derived-allele frequency at each locus. One sister undergoes diploid viability selection with positive relative fitnesses `(a,h,b)` for `AA,AB,BB`.

For arbitrary finite initial-frequency spectra, the population contrast `D*` — **the ratio of expected ABBA/BABA counts** — has exactly the open interval between `(h−a)/(h+a)` and `(b−h)/(b+h)` as its attainable set, unless `h²=ab`, when it is constant. Thus multiplicative fitness is necessary and sufficient for spectrum-independent population calibration. Arbitrary finite sequences of multiplicative selection episodes give `D*=(R−1)/(R+1)`, where `R` is the product of allele-odds multipliers. Any contrast in `(-1,1)` can arise without migration. A locuswise inverse-odds score has expectation zero under supplied frequencies and fitnesses.

For two selected sisters, spectrum independence holds exactly when the positive fitness triples are proportional or both multiplicative. Three interior frequencies certify the property. With cumulative multiplicative doses `R1,R2`, `D*=(R2−R1)/(R2+R1)`.

### The actual sampled ratio at few loci

The extension directly addresses the random denominator. It gives the complete joint law of ABBA/BABA counts under heterogeneous independent loci, including uninformative outcomes, exact conditional tails, and the actual mean `μ = E[Dhat | M>0]`. It permits arbitrary dominance and per-locus fitnesses.

If `t_i` is locus informativeness, `d_i` its conditional contrast, and `e_i=E[1/(1+M_{−i})]`, then

\[
\mu=\frac{\sum_i t_i d_i e_i}{P(M>0)},\qquad
\sum_i t_i e_i=P(M>0).
\]

The exact bias against `D*` is a sum over locus pairs, with sign governed by the ordering of local contrasts and informativeness. The paper factors this further through `ab−h²` under a common fitness triple. Common conditional contrasts make `μ=D*` exactly, including the multiplicative-selection case.

**The two expectations can have opposite signs under one biological selection model.** With fitnesses `(1,2,1)`, initial frequencies `1/10,7/10`, and common third-population derived frequency `9/10`,

\[
D_* = \frac{13}{4695}>0,
\qquad E[\widehat D\mid M>0]=-\frac{1181}{162285}<0.
\]

This is an open parameter family: for the same two initial frequencies and common third-population frequency `0<z≤1`, the conditional sampled mean is negative exactly when `z>52/189`. The population contrast remains positive. The example concerns expectations, not reliable evolutionary inference from two observations.

Selection bias, multiplicative fitness, ratio-estimator bias, and generic categorical convolution are established. The proposed contribution is the exact D-specific calibration, finite-ratio decomposition, and biological sign-reversal family. [RESEARCH.md](RESEARCH.md) distinguishes these claims from known results and documents the repository audit. Earlier repository notes screened this question but contained no original theorem attempt. The later 402-ref audit found only this package for `durand2011.1`.

## Exact calculator

From this directory:

```sh
python3 code/finite_loci.py code/reversal.json --threshold 0 --distribution
```

The JSON input supplies exact rational fitnesses and locus frequencies, globally or per locus. The output includes the probability that the statistic is undefined, `D*`, the conditional mean and variance, inclusive upper/lower tails, and optionally the full count and ratio laws. The full law uses `O(n³)` rational operations and `O(n²)` storage; a separate exact mean calculation uses `O(n²)` operations and `O(n)` storage. These are arithmetic-operation counts, not bit-complexity bounds. All-zero information returns an explicit undefined status.

Parameters are treated as fixed and supplied. The calculator does not estimate nuisance parameters or correct linkage. Its generic convolution algorithm is credited to established probability methods.

## Deliverables and verification

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Shared definitions](lean/DSelection/Defs.lean), [selection proofs](lean/DSelection/Main.lean), and [finite-locus proofs](lean/DSelection/FiniteLoci.lean).
- [Exact calculator](code/finite_loci.py), [original checks](checks/verify.py), and [independent finite-locus checks](checks/verify_finite_loci.py).
- [Palomar Challenge](lean/palomar/DSelection/Challenge.lean), [Solution](lean/palomar/DSelection/Solution.lean), [configuration](lean/palomar/DSelection/comparator.json), [metadata](lean/palomar/DSelection/formalization.yaml), and [submission instructions](SUBMISSION.md).

The proof draft has been source-reviewed and aligned with the numbered paper claims. The new probability layer is an explicit normalized finite experiment, rather than an assumption about the desired law. The merged count table is proved to preserve every payoff expectation. Exact checks independently enumerate 9,658 ternary outcome words, compare 286 nondegenerate experiments plus four undefined cases, and verify 1,430 exact tail calculations. Earlier algebraic checks cover 7,311 cases.

**No Lean compilation, kernel check, Comparator, NanoDa, or external submission has occurred.** Only Challenge targets intentionally contain `sorry`. Claims remain self-assessed and subject to review. Real division is totalized in Lean; statistical interpretations explicitly require valid probabilities and a positive conditioning probability.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/verify_finite_loci.py
python3 lean/scripts/check_package.py
cd docs && latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DSelection/comparator.json
```

The project uses the reference layout and pinned `v4.37.0-rc1` Lean/Mathlib dependencies. The Challenge imports only Mathlib and copies the definitions exactly; the Solution restates all targets through the implementation library.

## Closure boundary

The finite-locus sampling problem is now exact **conditional on the supplied viability-selection model and independent loci**. The remaining general Durand problem requires a law for allele frequencies or genealogies under selection, drift and linkage, or a justified way to estimate those nuisance quantities. A count-law calculation cannot determine that missing biological law. This package neither identifies selection parameters from D alone nor separates selection from migration using full genomic data. The original question remains **Partial**.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex drafted the mathematics, Lean source, computational checks, and packaging. No person has reviewed the proof line by line. Apache-2.0, under the repository license.
