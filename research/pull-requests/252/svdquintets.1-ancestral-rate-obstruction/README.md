# An ancestral-rate obstruction to quintet rank tests

**Research status: Claimed.** Negative answer to the five-taxon rank characterization under the MSC, stationary JC69 and freely varying positive population-specific rates, including internal populations. See [STATUS.md](STATUS.md) for the exact catalogue question and remaining scope.

This directory addresses **`svdquintets.1`** with an exact counterexample and a broader rank classification. Under the multispecies coalescent and stationary JC69, a genuine five-taxon species-tree split can have **full flattening rank 16**, even though the quartet criterion would require rank at most 10.

Only **one ancestral population's mutation rate changes**. All branch durations, mutation rates and coalescence rates are positive. The obstruction persists on an open parameter region and is generic when population-specific rates vary freely.

The [draft paper](docs/paper.pdf) strengthens this to a classification: for `n ≥ 5`, two-leaf flattenings are generically rank 10 for rooted cherries and rank 16 otherwise. A valid unrooted cherry need not be rooted. This limits the unrestricted rank characterization; it does **not** by itself show that SVDquintets' score-based topology estimator is inconsistent.

**Verification status:** independently source-reviewed, **uncompiled** Lean draft. The proof library and independent Solution contain complete proofs with no custom axioms or admissions. Only Challenge contains intentional placeholders. Exact rational computations, an independent labeled-coalescent numerical audit and document checks were run. No Lean compilation, kernel audit, Comparator/NanoDa run, external Palomar submission or human specialist review is claimed.

## The witness

Use the rooted tree

\[
T=(a,(b,(c,(d,e))))
\]

with internal node ages `log 2`, `2 log 2`, `3 log 2`, `4 log 2`, from the `de` ancestor to the root. Every pairwise coalescence rate equals 1. Every JC decay rate equals 1 except the finite population ancestral to `bcde`, whose rate equals 2. Ordinary JC mutation rates are `3/4` times these decay rates.

| Two-leaf side | Valid unrooted split? | Rooted cherry? | Exact rank |
| --- | --- | --- | ---: |
| `ab` | Yes | No | **16** |
| `de` | Yes | Yes | **10** |
| Each of the other eight pairs | No | No | **16** |

Returning the changed rate to 1 restores rank 10 for both valid quintet splits. Every four-taxon marginal of the counterexample retains rank 10 on its correct quartet split.

The proof uses the `Z₂ × Z₂` Fourier representation of JC69. Backward in time, charges coalesce by XOR; each nonzero charge contributes its population's decay rate. The six possible charge-pair mergers give a finite exact first-event recurrence. Integer rates and durations in multiples of `log 2` make all Fourier entries rational.

After removing the nonzero pendant attenuation factors, a selected `16 × 16` minor is block diagonal with blocks `B₀, B₁, B₁, B₁`. Their exact determinants are

\[
\det B_0=\frac{160296856817}{7038197350156940083200},\qquad
\det B_1=\frac{27403040569}{11119547447836518824017920000}.
\]

Both are positive. The Lean draft calculates the selected entries **from the population model**, proves that they equal the displayed blocks, and carries rank 16 through the positive pendant factors and the inverse Walsh transform to the literal site-pattern flattening.

## Why the obstruction starts at five taxa

A rooted cherry has exchangeable ancestral leaf indices after its pendant transitions are removed. Its 16 rows therefore reduce to four diagonal and six unordered off-diagonal types, giving rank at most 10.

On a quartet, every correct split has a rooted cherry on at least one side. On the displayed quintet, the correct split `ab | cde` has no rooted cherry on its two-leaf side. The rooted cherry `de` merely reduces its 64 columns; that does not force rank 10.

For any rooted binary tree with at least five taxa, an unrooted cherry that is not rooted has the form `(a,(b,R))`. Choosing three leaves from `R` produces the five-taxon caterpillar. The witness extends to the larger tree by subdividing paths and adding the omitted taxa. MSC sampling consistency preserves its five-taxon marginal, and a full-row-rank marginal forces the entire two-leaf flattening to have rank 16. Analyticity then yields the generic classification.

## Reproduce the exact calculation

The exact check uses only Python's standard library:

```sh
python3 checks/verify.py
```

It checks:

- All **1,024 Fourier coordinates**, using independent forward individual-charge and backward count-state implementations.
- The selected minor, both distinct rational determinants and all charge-block identities.
- All **1,024 literal site probabilities**, each strictly positive, summing exactly to 1.
- All **10 literal and Fourier flattening ranks**, with exact rational elimination.
- The all-rates-one control and all **five quartet marginal ranks**.

[`checks/certificate.json`](checks/certificate.json) contains the complete reproducible values, selected row/column patterns, blocks and determinants. To regenerate it:

```sh
python3 checks/verify.py --write
```

The independently written audit retains **all labeled lineages, including zero-charge lineages**, and evolves the full population CTMC by matrix exponentiation:

```sh
python3 checks/independent_labelled_coalescent.py
```

This audit requires NumPy and SciPy. It checked 256 total-charge-zero characters for the witness and 256 for the clock control, agreeing with the exact formulas to at most `2.220446049250313 × 10⁻¹⁶`. Its [record](checks/independent-labelled-results.json) identifies the method and numerical tolerance. Numerical validation is independent corroboration, not the determinant proof.

## Paper, proof and submission files

| Component | Location |
| --- | --- |
| Manuscript and rendered PDF | [`docs/paper.tex`](docs/paper.tex), [`docs/paper.pdf`](docs/paper.pdf) |
| Exact model and charge recurrence | [`lean/QuintetRank/Defs.lean`](lean/QuintetRank/Defs.lean) |
| Model-to-minor certificate and real rank | [`lean/QuintetRank/Certificate.lean`](lean/QuintetRank/Certificate.lean) |
| Pendant and inverse-Walsh transport | [`lean/QuintetRank/Transport.lean`](lean/QuintetRank/Transport.lean) |
| Cherry, marginalization and neighborhood lemmas | [`lean/QuintetRank/Structure.lean`](lean/QuintetRank/Structure.lean) |
| Analytic nonzero-minor density | [`lean/QuintetRank/Genericity.lean`](lean/QuintetRank/Genericity.lean) |
| Detailed statement and scope alignment | [`docs/PROOF_MAP.md`](docs/PROOF_MAP.md) |
| Independent Palomar files | [`lean/palomar/QuintetRank/`](lean/palomar/QuintetRank/) |
| Submission entry points and deferred formal checks | [`SUBMISSION.md`](SUBMISSION.md) |

The package contains **32 Comparator targets and 32 theorem declarations**. Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The independent Challenge and Solution import only Mathlib and preserve the exact definitions and theorem headers. Solution does not import Challenge or the project library. The synchronization check is

```sh
python3 lean/scripts/sync.py --check
```

The permitted standard axioms are configured as `propext`, `Quot.sound` and `Classical.choice`; no successful runtime axiom audit is inferred from that configuration.

## Prior work and source boundary

The ordinary quartet rank theorem is due to [Chifman and Kubatko (2015)](https://doi.org/10.1016/j.jtbi.2015.03.006). [Allman, Long and Rhodes](https://arxiv.org/abs/2303.07383) explain its rooted-cherry symmetry mechanism. [Richards and Kubatko (2022)](https://doi.org/10.1016/j.jtbi.2022.111078), and Richards' [2021 thesis, Chapter 3](https://rave.ohiolink.edu/etdc/view?acc_num=osu1618507147603501), explicitly allow mutation rates on internal populations to vary. [SVDquintets (2022)](https://doi.org/10.1101/2022.06.01.494348) motivates the five-taxon rank question.

The SVDquintets public abstract and official metadata were retrieved; its full text remained inaccessible during this audit. The manuscript therefore states the model independently and does not attribute uninspected restrictions, experiments or implementation behavior to that paper.

The formal draft verifies the exact finite closed model calculation and its matrix consequences. The stochastic interpretation of the charged process, standard MSC sampling consistency, JC Fourier diagonalization, elementary tree restriction facts, existing quartet rank results and the real-analytic zero-set theorem are external background, explicitly separated in the paper and proof map. The general graph classification is a mathematical corollary of those facts and the formalized witness and marginalization step.

The result does not concern a model that changes only terminal rates, does not invalidate SVDQuartets and does not establish score reversal or estimator inconsistency. The exact obstruction shows which additional assumptions a rank-ten quintet characterization needs.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex drafted the mathematics, Lean source, checks and manuscript, with independent coordinating source and model review. No original author was contacted or endorsed the draft. Apache-2.0; see [LICENSE](LICENSE).
