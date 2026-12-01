# Partial — corrected star laws and finite-locus counterexamples

Question **`cai2020.1`** asks whether the star phylogeny minimizes the variance of Cai and Ané's quartet-outlier statistic at a fixed taxon count. The original conjecture follows an **asymptotic** calculation. This directory supplies corrected coalescent tables, an exact calibration algorithm, a whole-data finite-locus counterexample, and explicit finite/conditional certificates toward the intended asymptotic comparison.

**Overall status: Partial.** The numbered core statements have matching, source-reviewed Lean proof drafts. They have **not been compiled**. No kernel, Comparator, NanoDa, or external submission success is claimed. The continuous-time and Gaussian identification bridges are explicit; they are not silently included in the formal claims.

## Main results

1. **The published star joint laws need correction.** With the category indexing in the paper, two quartets sharing two or three taxa have laws

   ```text
   P2 = [[37,19,19], [19,28,28], [19,28,28]] / 225
   P3 = [[ 3, 1, 1], [ 1, 3, 1], [ 1, 1, 3]] / 15.
   ```

   These are calculated from the actual Kingman merger recursion, independently checked by weighted rooted-tree enumeration. The five-taxon law also follows from the fifteen equally probable unrooted quintets. Overlap-zero and overlap-one quartet laws are independent.

2. **An explicit finite-time network lowers the variance.** Each sampled lineage independently chooses one of two ancestral demes with probability one half, coalesces there for time `T`, then joins the root population. With `x = exp(-T)`, its six-leaf balanced-shape mass is

   `b(x) = 31/160 + 3x²/64 − 3x⁴/32 + x⁶/16 − 3x¹⁰/320`.

   At `T = log 3`, this is `3895/19683 < 1/5`. The finite backward-equation certificate checks the exact polynomial, its initial values, support, and generator identities. The interpretation as a continuous-time network probability uses the stated backward-system uniqueness and network/process bridges.

3. **A whole-data finite experiment gives a strictly positive exact gap.** Draw three complete gene trees on six taxa; use the published likelihood-ratio outlier rule at significance `1/20`. On all fifteen quartets, both models have mean outlier count `5/3`. Their variance and source-centred second-moment gaps are both

   `2457763055567872 / 2444957193623956875 ≈ 0.001005237663`.

   The Lean draft explicitly constructs all 105 distinct unrooted gene trees and sums all ordered three-tree datasets with their integer weights. It checks both first and second moments, so the variance conclusion does not assume a proposed covariance formula. A separate Python enumeration checks the same `2 × 105³` whole-data cases. The finite covariance-row gap extends algebraically by the factor `(n−4)(n−5)/2`; its application to the donor-fan family for every `n ≥ 6` uses sampling consistency.

4. **Exact calibration is practical for moderate locus counts.** The reference implementation computes single-quartet rejection, pairwise rejection, the variance, and the source-centred second moment in `O(m³)` arithmetic operations and `O(m²)` count states. It uses exact rational arithmetic. Its compressed recurrences agree with a separate full-count convolution. The all-locus count experiment is covered by Lean; the program's global compression and complexity argument are an explicitly unformalized implementation appendix.

5. **The intended asymptotic comparison has an explicit analytic boundary.** Corrected Gaussian correlations are `(6/25,0)` for overlap two and `(2/5,2/5)` for overlap three. The network reduces the former to `(23578/98415,0)`. A source-reviewed Lean theorem proves strict comparison from two explicit convergent Hermite-series representations and their positive leading coefficient. The paper gives the standard Gaussian argument supplying those hypotheses, but its CLT/integral/Hermite identification is not formalized here. This is why the original question remains labelled Partial.

At significance `.05`, the corrected asymptotic 23-taxon star expression is approximately `21.122434431851`; the published constants give `12.702155457104`. These are asymptotic values, separate from the three-locus counterexample. A network below the corrected star baseline does **not** by itself refute the smaller published expression as a possible universal numerical lower bound. The global infimum and that distinct numerical inequality remain unresolved here.

## Paper and formal coverage

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Research and novelty audit](RESEARCH.md).
- [Formal boundary and remaining work](STATUS.md).
- [Palomar handoff](SUBMISSION.md).
- [Independent Challenge](lean/palomar/StarVariance/Challenge.lean), [Solution](lean/palomar/StarVariance/Solution.lean), [Comparator configuration](lean/palomar/StarVariance/comparator.json), and [v0.4 metadata](lean/palomar/StarVariance/formalization.yaml).

| Paper statement | Lean content |
| --- | --- |
| Theorem 1 | Actual merger-history recursion; all four exact overlap tables; explicit disagreement with source tables |
| Theorem 2 | Rational covariance, contrast eigenvectors, standardized correlations |
| Theorem 3 | All-locus count normalization; pair-operator nonnegativity and additivity; marginal and product factorization |
| Theorem 4 | Actual finite weighted indicator sums with visible common-mean and off-diagonal-row hypotheses |
| Theorem 5 | Finite backward-equation coefficient certificate, exact polynomial, factorization and witness |
| Theorem 6 | 105 distinct gene encodings; weight normalizers; full-data first and second moments; actual variance gap |
| Theorem 7 | Conditional positive Hermite-series comparison with explicit `HasSum` and coefficient hypotheses |

The independent Palomar environments contain all **93 public theorem targets**. They import only Mathlib and share theorem-free definitions. The Solution contains actual proof bodies and has no admissions; the Challenge's 93 placeholders are deliberate. The anticipated standard-axiom whitelist is not a completed dependency audit.

## Reproduce the completed checks

Python 3.10 or newer and its standard library suffice for the mathematical checks. PyYAML and jsonschema are needed only for the metadata-schema check. From this directory:

```sh
python checks/verify.py
python checks/verify_demes.py
python checks/finite_loci.py --taxa 6 --loci 3 --method g --alpha 1/20
python lean/scripts/sync_and_audit.py
python lean/scripts/sync_and_audit.py --schema /path/to/v0.4.schema.json
python checks/package.py
```

The independent checks include four merger-history tables, rooted-tree enumeration through eight leaves, 36 compressed/full-count comparisons, 1,980 category-permutation checks, 7,230 complete five-taxon datasets, two independent two-deme recursions, 93 canonically represented reachable forest states, both six-leaf shape orbits, and all `2 × 105³` six-taxon whole-data cases. The Gaussian numerical enclosures are conditional on the stated analytic series identity. See `checks/verification.txt` and `checks/palomar_source_audit.json` for the recorded runs.

To regenerate the manuscript:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Lean compilation is deliberately deferred as requested. The pinned toolchain, Mathlib manifest, axiom-audit scripts and optional build instructions are supplied for later execution in [SUBMISSION.md](SUBMISSION.md). Large finite `decide` checks may be expensive to reduce in Lean.

## Prior work and attribution

The original problem is from Cai and Ané, *Bioinformatics* 37(5), 634–641 (2021), [doi:10.1093/bioinformatics/btaa863](https://doi.org/10.1093/bioinformatics/btaa863). Its [public article and supplement](https://par.nsf.gov/servlets/purl/10225145) provide the exact statistic and the disputed tables. Search found no earlier repository treatment or published resolution/correction; that is an audit finding, not a guarantee of novelty. Standard Kingman consistency, backward equations, CLTs and Hermite expansions are background results, not claimed new methods.

Prepared 29 November 2026 under The-Anh Vu-Le's direction with OpenAI Codex (GPT-6 Astra Pro) and independent agent reviews of the finite and analytic scopes. No independent human review or original-author endorsement is claimed.
