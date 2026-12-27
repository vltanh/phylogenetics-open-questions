# Research and source audit

Date: 29 November 2026 (America/Chicago; 30 November UTC).

## Selection

`questions.tsv` records `multi-spam.1` as the theoretical branch-length extension of Dencker et al., DOI [10.1093/nargab/lqz013](https://doi.org/10.1093/nargab/lqz013). The last discussion paragraph asks for full trees with branch lengths from the same quartet P-blocks. Exact repository PR searches for `multi-spam` and `"Multi-SpaM"` returned no matches during the initial screen. This is evidence of no repository match, not a claim that nobody has studied related distances.

## Prior work credited

- [FSWM (2017)](https://doi.org/10.1093/bioinformatics/btw776): filtered spaced-word pairs, mismatch proportions and JC distances are existing methods.
- [Read-SpaM (2019)](https://doi.org/10.1186/s12859-019-3205-7): regional-similarity bias is known; fragmenting a genome and averaging estimates is described as a rough mitigation.
- [App-SpaM (2021)](https://doi.org/10.1093/bioadv/vbab027): threshold-dependent bias is acknowledged; placement and branch estimation from related pairwise distance information are established.
- [Quartet-block indel signal (2022)](https://doi.org/10.1371/journal.pcbi.1010303): uses distances between pairs of quartet blocks as indel characters. It is distinct from exact substitution-score ascertainment correction within a block.
- [Lewis (2001)](https://doi.org/10.1080/106351501753462876): ascertainment-conditioned phylogenetic likelihood is established methodology.

Queries for spaced-word ascertainment correction, spaced-word leave-one-out correction, complete-fiber selection, and Multi-SpaM branch lengths located no direct previous characterization of the proposed maximal row-margin rule. The general idea of separating estimation from selection and the elementary finite-product factorization are not claimed as novel. The proposed contribution is the exact multi-anchor graph characterization, its observable composition and executable correction under the specified sampling law. A bounded search cannot certify novelty.

## Audited public source

Repository: [tdencker/multi-SpaM](https://github.com/tdencker/multi-SpaM), public `master`, read through the GitHub connector.

| File | Observed Git blob SHA | Relevant behavior |
|---|---|---|
| `src/randommatchfinder.cpp` | `8bafaa111e474ef1b1059964e111227bb5abcf7f` | Exact score matrix; random reference; shuffled partner search; score loop includes all positions; non-strict threshold; selected occurrences replaced by dummy words. |
| `src/options.cpp` | `c671fadd916fa3f29b7fc758a0c8d4b083343150` | Defaults: weight10, don't-care100, min-score0, quartet size4. |
| `src/raxmlwrapper.hpp` | `95a3d8a1afb081eb1637fc8c2e104a0ec92fcc99` | Additional rejection for illegal symbols, absent nucleotide types, model/likelihood failures. |

The paper's conceptual positive don't-care gate is represented by integer `threshold=1` and zero seed offset. The code's non-strict all-position gate requires `threshold=0` and the actual fixed seed contribution. The general theorem supports an arbitrary symmetric fixed offset matrix. This does not erase other code-level sampling gates.

## Established

For any finite number of taxa, any symmetric integer score with an off-diagonal global minimum `m`, and a fixed symmetric remainder matrix `R`, universal acceptance under all site replacements is equivalent to one row satisfying `R_ab >= threshold - m` for every other taxon. If the row condition fails, the failure graph has no isolated vertex. A maximal independent set colors its vertices with two symbols attaining `m`, giving a concrete rejecting replacement. Thus the exact maximal rest-measurable accepted fiber is computable in O(n²) operations per site.

The full iid assignment law is explicitly a product over actual columns. Coordinate reindexing, score replacement and finite summation yield the population retained-feature identity without assuming an observed moment formula. For the published score, feasible reuse with `n` remaining columns and common seed offset `c` is exactly `threshold + 125 <= c + 100 n`.

## Timeboxed avenues and remaining scope

1. General conditional-likelihood identifiability was considered. Accepted count-vector affine span gives a standard exponential-family criterion; it would not be a sufficient novelty claim by itself.
2. Rare all-constant filler blocks could identify pattern probability ratios, but a direct estimator would be inefficient. The maximal complete-fiber rule retains all qualifying sites and all sites of sufficiently high-margin blocks.
3. Original adaptive sampling was audited rather than equated to score-only truncation. Even repeated random reference selection among fixed quartet occurrences can produce a number-of-successful-anchors weight. A 3,125-world exact example changes the corrected mismatch ratio from `1/10` to `4/43`; full partner competition and depletion are more involved.
4. Inverse propensity weighting would require actual known inclusion probabilities. These are not derived for the original sampler. No automatic correction of its saved output is claimed.
5. Homology contamination, block-level rate mixtures, indels and overlapping windows remain. In particular a block-level rate mixture can change its component weights under the postfilter, although the conditional-within-component identity remains true.

The package is a Partial original answer and a Claimed scoped exact characterization. It is ready for review as a draft, not for claims of complete original-problem resolution or certified biological accuracy.
