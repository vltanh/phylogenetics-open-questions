# Palomar submission snapshots

Both packages are prepared as independent public snapshots. No Palomar entry has
been registered. The papers and metadata identify the formalization boundaries
and the absence of human line-by-line review.

## Root-blob quartet positivity — `ane2024.1`

| Field | Value |
| --- | --- |
| Repository | [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) |
| Exact commit | `37f4c550185b0ff63aec00bda0e293df861df8c0` |
| Snapshot | [palomar/blob-tree-root-positivity](https://github.com/vltanh/phylogenetics-open-questions/tree/37f4c550185b0ff63aec00bda0e293df861df8c0) |
| Project path | `lean` |
| Comparator configuration | `lean/palomar/RootBlob/comparator.json` |
| Formalization metadata | `lean/palomar/RootBlob/formalization.yaml` |
| Manuscript | [Eight-page PDF](https://github.com/vltanh/phylogenetics-open-questions/blob/37f4c550185b0ff63aec00bda0e293df861df8c0/docs/paper.pdf) |
| Statements | Fifteen independent Challenge/Solution comparisons |
| Verified proof commit | `c1d51e51d89fb2fbb7224bb4f44c348159cbe2b2` |
| Verified CI | [Run 46279592564, job 141398509585](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46279592564/job/141398509585) |

The formal result derives quartet-kernel positivity, an energy identity, the
one-third matching bound and a stem refinement from concrete finite binary
genealogies and explicit pair-marginal consistency. Additional statements prove
generator restriction, normalized parental routing, finite shared-latent
mixtures, exact finite clock-history restriction and a normalized Poisson mixture
at a common capacity.

The full network-to-genealogy correspondence remains a paper argument. Capacity
independence, population-indexed network execution, root completion and final
genealogy extraction, and continuous Dirichlet integration remain formalization
obligations. The common-capacity identity alone does not establish consistency
across all sample sizes.

## Quadratic reconstruction and finite-data inference — `frohn2025.1`

The same reconstruction result addresses the quadratic target in `huber2025.2`.

| Field | Value |
| --- | --- |
| Repository | [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) |
| Exact commit | `37be0ee05a52a274b75e0520f3c8a1939325479b` |
| Snapshot | [palomar/blob-tree-quadratic-queries](https://github.com/vltanh/phylogenetics-open-questions/tree/37be0ee05a52a274b75e0520f3c8a1939325479b) |
| Project path | `lean` |
| Comparator configuration | `lean/palomar/BlobQueries/comparator.json` |
| Formalization metadata | `lean/palomar/BlobQueries/formalization.yaml` |
| Manuscript | [Ten-page PDF](https://github.com/vltanh/phylogenetics-open-questions/blob/37be0ee05a52a274b75e0520f3c8a1939325479b/docs/paper.pdf) |
| Statements | Twenty-three independent Challenge/Solution comparisons |
| Verified proof commit | `c391969d42e4046359129734293a582b5cea9b12` |
| Verified CI | [Run 46283163272, job 141409699685](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46283163272/job/141409699685) |

Lean verifies the actual adaptive query traces of search, weak-stem expansion
and complete reconstruction under explicit geometric interface contracts,
including the `14 n²` bound. An IO interpreter is checked against the pure trace.
The request cap gives an unconditional `14 n²` bound for every dataset.

The statistical development proves stable concordance-factor decoding, adaptive
reference-trace replay, concentration from independent bounded observations,
and failure probability at most `84 n² exp(-M γ²/8)` at a positive gap `γ`, using
the same `M` independent gene trees for every query. Wrong completed outputs and
budget exhaustion both count as failure. The statistical theorem compares with
the exact program output and takes its query bound as a hypothesis; the separate
reconstruction theorem supplies that bound under its geometric contracts.

Raw network-to-interface instantiation, centroid construction, persistent-cut
substitution and construction of valid graph expansion plans remain paper
arguments. CF-to-quarnet identification uses the cited generic standard-NMSC
theorem. Gene-tree estimation error and sequence-length guarantees are outside
the result. The `O(n⁴)` complete B-quartet-table consequence assumes compatible
exact data; it does not settle arbitrary noisy-table least closure in
`allman2023.5`. The unknown-margin consistency corollary is not a separate Lean
limit theorem.

## Verification and use

Use the **exact commit** and the three repository-relative paths above. Branch
names are convenient for browsing; the immutable commit identifies the package.
Each snapshot contains its own complete license, paper, checks, pinned Lean
project and submission metadata.

The cited CI jobs passed the complete Lean build, all-declaration axiom audit,
default sandboxed Comparator, Lean-kernel replay and independent NanoDa
verification: **15 RootBlob and 23 BlobQueries statements**. The proof libraries
and Solutions contain no admissions; intentional placeholders occur only in
the independent Challenges. The permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`.

The snapshots preserve the Lean proof and definition sources, toolchains,
dependency manifests and Comparator configurations of their cited verified
commits. The verification documentation and PDFs were finalized afterward, and
the temporary diagnostic was removed. Published PDFs and configurations were
checked after fetching the exact snapshot commits.

Both packages passed metadata-schema and submission-structure checks against the
published [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and [submission implementation](https://github.com/PalomarRegistry/PalomarSubmission).
They use Lean `v4.37.0-rc1` and Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with matching toolchains.
Reproduction commands and the pinned NanoDa installation are documented in the
package READMEs and the [CI workflow](../../.github/workflows/blob-tree-proofs.yml).

Mechanical verification does not certify the complete network-model
correspondence, novelty or peer review. Those limits are preserved in each
metadata file.
