# Independent population-rate mixtures preserve the METAL tree metric

**Research status: Partial.** An explicit data-requirement guarantee for identical finite population-specific rate laws drawn independently across populations and loci; arbitrary within-locus site dependence is allowed. See [STATUS.md](STATUS.md) for the exact catalogue question and remaining scope.

This directory gives a partial answer to catalogue question **`metal.1`**: extend the data-requirement analysis of direct sequence species-tree inference to mutation rates that vary across loci. The result covers arbitrary finite rate distributions that vary by population, with independent draws across populations and loci. Population sizes may differ and no molecular clock is imposed.

The population-specific rate laws must be the same across loci. A rate is drawn once per population per locus, independently of the genealogy, and shared by every lineage in that population. Arbitrarily correlated population rates are outside the result; published nonclock counterexamples already rule out that unrestricted extension.

**Status:** research draft with independent agent source review and exact rational checks. The Lean proofs contain no proof holes or custom axioms outside the intentional Challenge placeholders, but have **not been compiled or kernel checked**. The package is prepared for submission; no external Palomar submission or human expert review is claimed.

## Results

The [paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), and [proof map](docs/PROOF_MAP.md) establish the following chain.

1. **Exact nonclock additivity.** Averaging independently over populations preserves the pairwise correlation product. The original METAL distance is therefore additive on the species tree, without estimating the rate distributions or reconstructing gene trees.
2. **Complete collapse criterion.** A positive-duration internal edge has zero effective length exactly when its parent ancestral factor equals one and the local mutation rate is always zero. With positive-duration ancestry, this is exactly absence of mutation on that edge and all populations above it. A positive root rate with positive probability suffices to resolve every positive-duration internal edge, even when every finite-edge rate is zero.
3. **Explicit data bounds.** Positive upper and lower envelopes on mutation and coalescence rates give uniform correlation and internal-edge margins. Weighted METAL followed by neighbor joining succeeds with probability at least `1 − δ` once the effective number of loci reaches an explicit threshold. For bounded diameter and fixed rate envelopes, equal weights require `O(f⁻² log(n/δ))` loci, even when each locus contains only one site.
4. **Unequal loci and dependence within loci.** Sites within a locus may be arbitrarily dependent. For deterministic weights `aℓ` summing to one, the effective locus count is `1/Σ aℓ²`; ordinary concatenation gives `(Σ kℓ)²/Σ kℓ²`. Independence is required across loci.
5. **Fixed-GTR extension.** A fixed stationary reversible substitution matrix with independent population-specific scalar mixtures retains additive log-det distances. This is a structural extension; the explicit finite-sample bound is for JC69.

### The key inequality

For an edge of duration `t`, coalescence rate `c`, random JC decay rate `R`, and parent ancestral factor `F`, write

\[
g=\mathbb E e^{-Rt},\qquad
F'=\mathbb E\left[\frac{c}{c+2R}(1-e^{-(c+2R)t})+e^{-(c+2R)t}F\right].
\]

Early coalescence and the second-moment inequality give

\[
F'\geq\mathbb E e^{-2Rt}\{1-e^{-ct}+e^{-ct}F\}\geq g^2F.
\]

Thus the effective internal length `−log g + ½ log F′ − ½ log F` is nonnegative. Strictness and equality follow from the same inequality. Independence separates the descendant populations from the shared ancestry; summing these lengths then telescopes to the actual negative log correlation.

### Quantitative guarantee

Under `c− ≤ c ≤ c+` and `0 < r− ≤ R ≤ r+`, including the root population, let `D` bound pairwise finite species-path durations and `f` bound internal durations below. Set

\[
\rho=e^{-r_+D}\frac{c_-}{c_-+2r_+},\qquad
\beta=\frac12\log\left[1+\frac{2r_-}{c_+}(1-e^{-c_-f})\right],\qquad
\eta=\rho(1-e^{-\beta/4}).
\]

It suffices that

\[
m_{\mathrm{eff}}\geq\frac{8}{9\eta^2}\log\frac{n(n-1)}\delta.
\]

This is a conservative sufficient guarantee. It is not a practical prediction of the smallest dataset or a minimax claim. The ordinary METAL correction multiplies our normalized distances by `3/4`, which does not change the reconstructed topology.

## Reference implementation

[`checks/metal.py`](checks/metal.py) is a standard-library implementation of weighted mismatch estimation, the METAL distance, and neighbor joining. It reports saturation when an empirical pair correlation is nonpositive. It accepts a JSON list of loci with aligned A/C/G/T strings and optional rate envelopes.

```sh
python3 checks/metal.py checks/example.json
python3 checks/metal.py checks/example.json --weighting sites
```

Equal locus weighting is the default. Taxa and sequence lengths must agree within each locus, and all loci must contain the same taxa. The supplied example recovers the split `A B | C D`. This implementation does not infer nuisance parameters, repair missing taxa, or estimate its own rate envelopes.

## Lean and Palomar

The library begins with finite probability laws and the explicit coalescent formulas. Its nested finite expectations derive the population factorization; additivity is not assumed. The package contains **32 principal Comparator targets** and **102 theorem declarations**.

| Component | Files |
| --- | --- |
| Finite rate laws and model definitions | [`Defs.lean`](lean/RandomRates/Defs.lean), [`FiniteMean.lean`](lean/RandomRates/FiniteMean.lean) |
| Single-population inequalities and exact equality cases | [`Coalescent.lean`](lean/RandomRates/Coalescent.lean), [`Edges.lean`](lean/RandomRates/Edges.lean) |
| Independent expectations and metric construction | [`Paths.lean`](lean/RandomRates/Paths.lean) |
| Explicit parameter envelopes | [`Bounds.lean`](lean/RandomRates/Bounds.lean) |
| Logarithm, quartet and probability stability | [`Sampling.lean`](lean/RandomRates/Sampling.lean) |
| Bounded-independent-variable concentration | [`Concentration.lean`](lean/RandomRates/Concentration.lean) |
| Neighbor-joining pendant-shift identities | [`NeighborJoining.lean`](lean/RandomRates/NeighborJoining.lean) |
| Independent submission files | [`Challenge.lean`](lean/palomar/RandomRates/Challenge.lean), [`Solution.lean`](lean/palomar/RandomRates/Solution.lean) |
| Configuration and metadata | [`comparator.json`](lean/palomar/RandomRates/comparator.json), [`formalization.yaml`](lean/palomar/RandomRates/formalization.yaml) |

Challenge and Solution import only Mathlib. They contain the same definitions and theorem headers, with section binders preserved. Solution contains independent proofs and never imports Challenge or the local library. Only Challenge contains intentional `sorry` placeholders. The comparator allows only `propext`, `Quot.sound` and `Classical.choice`; this is an intended check, not a completed axiom audit.

Lean is pinned to `v4.37.0-rc1`, and Mathlib to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See [submission instructions](SUBMISSION.md) for the project path and deferred build checks.

The external background boundary is explicit: MSC pair sampling consistency, interpretation of the integrated exponential waiting-time law, JC/GTR spectral identities, elementary labeled-tree path combinatorics, and the classical neighbor-joining safety theorem are cited rather than fully re-formalized. The new finite formulas, inequalities, concentration application and pendant-shift algebra have complete Lean proof drafts.

## Checks performed

```sh
python3 checks/verify.py
python3 lean/scripts/sync.py --check
python3 checks/metal.py checks/example.json
```

The exact verifier uses rational arithmetic by choosing integral rates and durations that are integral multiples of `log 2`. It independently enumerates rate environments and compares them with the product formula. The saved [results](checks/results.json) report:

| Check | Count |
| --- | ---: |
| Single-population cases | 1,056 |
| Equality-boundary assertions | 1,584 |
| Pair correlations | 1,183 |
| Explicit environment assignments | 57,488 |
| Quartet comparisons | 625 |
| Envelope comparisons | 1,538 |
| Rooted trees | 122 |

The tree collection includes every rooted binary shape with labeled leaves on four and five taxa, plus larger examples. Exact checks support the derivation; they do not establish unrestricted correctness of the mathematics or the implementation. The LaTeX paper was compiled and rendered for visual inspection. Lean compilation, Comparator, NanoDa and kernel/axiom auditing remain unperformed as requested.

## Prior work and remaining scope

Dasarathy, Nowak and Roch introduced METAL and established deterministic nonclock additivity and data bounds ([2015](https://doi.org/10.1109/TCBB.2014.2361685)). Allman, Long and Rhodes established clock-constrained mixture results, deterministic nonclock fixed-class log-det additivity, and a correlated-rate nonclock counterexample ([2019](https://doi.org/10.1137/18M1194134)). Hill and Roch study lower bounds for a single random rate shared over a gene tree ([2025](https://doi.org/10.1007/s11538-025-01533-y)). Aliatimis and collaborators derive covariance formulas under a strict clock ([2026](https://doi.org/10.1186/s12859-026-06495-z)). The contribution here is the independent population-rate mixture class and its exact boundary and quantitative consequences.

Question `metal.1` remains open outside this subclass. Continuous laws, random time profiles within an edge, rates correlated between populations, changing substitution matrices, genealogy-dependent locus selection, and efficient data-dependent weighting are not claimed. The formal draft addresses finite laws directly; it does not assert an unproved approximation extension.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex drafted the argument, proof source, checks, implementation and manuscript, with independent agent review. No original author has been contacted or endorsed this draft. Apache-2.0; see [LICENSE](LICENSE).

## Reproducible archive

The complete handoff is in [submission.zip](submission.zip), with a
[payload manifest](SUBMISSION_FILES.sha256) and [archive checksum](submission.zip.sha256).
Run `python3 checks/package_submission.py --check` to verify it. The
[coordinating review](docs/COORDINATOR_REVIEW.md) records checks and limits.
