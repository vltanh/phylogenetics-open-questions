# Palomar submission snapshots

Both packages are prepared as independent public snapshots. No Palomar entry has
been registered. The papers and metadata state the formalization boundaries and
the absence of human line-by-line review.

## Root-blob quartet positivity — `ane2024.1`

| Field | Value |
| --- | --- |
| Repository | [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) |
| Exact commit | `ad986a3ec3e3bb4d6957b5edbe3cc1ea61c88c5d` |
| Snapshot | [palomar/blob-tree-root-positivity](https://github.com/vltanh/phylogenetics-open-questions/tree/ad986a3ec3e3bb4d6957b5edbe3cc1ea61c88c5d) |
| Project path | `lean` |
| Comparator configuration | `lean/palomar/RootBlob/comparator.json` |
| Formalization metadata | `lean/palomar/RootBlob/formalization.yaml` |
| Manuscript | [Six-page PDF](https://github.com/vltanh/phylogenetics-open-questions/blob/ad986a3ec3e3bb4d6957b5edbe3cc1ea61c88c5d/docs/paper.pdf) |
| Statements | Seven independent Challenge/Solution comparisons |
| Verified CI | [Run 46272484503, job 141376262728](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272484503/job/141376262728) |

The formal result uses concrete finite binary genealogies and explicit
pair-marginal sampling consistency. It derives quartet-slice positivity,
the energy identity, the one-third matching bound and stem refinements.
The continuous-time network coalescent and its correspondence with the
genealogy family are not separately implemented in Lean; the manuscript
gives that model argument.

## Quadratic reconstruction — `frohn2025.1`

The same result addresses the quadratic target in `huber2025.2).

| Field | Value |
| --- | --- |
| Repository | [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions) |
| Exact commit | `8dbfa1a6755591caa7a3547ec89eb5c90d8209b0` |
| Snapshot | [palomar/blob-tree-quadratic-queries](https://github.com/vltanh/phylogenetics-open-questions/tree/8dbfa1a6755591caa7a3547ec89eb5c90d8209b0) |
| Project path | `lean` |
| Comparator configuration | `lean/palomar/BlobQueries/comparator.json` |
| Formalization metadata | `lean/palomar/BlobQueries/formalization.yaml` |
| Manuscript | [Six-page PDF](https://github.com/vltanh/phylogenetics-open-questions/blob/8dbfa1a6755591caa7a3547ec89eb5c90d8209b0/docs/paper.pdf) |
| Statements | Eight independent Challenge/Solution comparisons |
| Verified CI | [Run 46272035562, job 141374879531](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272035562/job/141374879531) |

Lean verifies the executable search under explicit geometric oracle contracts,
including answer correctness, termination, compressed universal-test equivalence
and the `14 n²` query accounting. The graph-to-interface instantiation, centroid
existence and graph traversal implementation remain paper arguments. The formal
cost functional charges tournament calls and one classification per retained
candidate; it is not an instrumented IO-oracle trace.

## Verification and use

Use the **exact commit** and the three repository-relative paths above. Branch
names are convenient for browsing; the immutable commit identifies the submission.
Each snapshot contains its own complete license, paper, checks, pinned Lean
project and submission metadata.

The cited CI jobs passed the complete Lean build, axiom audit, default sandboxed
Comparator, Lean-kernel replay and independent NanoDa verification. The libraries
and Solutions contain no admissions; intentional placeholders appear only in the
independent Challenges. The permitted axioms are `propext`, `Classical.choice`
and `Quot.sound`.

The RootBlob snapshot has the same Lean sources, toolchain, dependency manifest
and Comparator configuration as verified commit
`0cad7d5f6141870a546cec8290e22d54a03277c7`; its verification documentation was then
updated and the temporary diagnostic script removed. The BlobQueries snapshot
is the exact question-directory tree from verified commit
`87151f86f9f338d1b4bf141ce89c6102acc6fb62`.

Both packages passed metadata-schema and submission-structure checks against the
published [Palomar policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and [submission implementation](https://github.com/PalomarRegistry/PalomarSubmission).
They use Lean `v4.37.0-rc1`; RootBlob's exact Mathlib revision uses the same
toolchain. Reproduction commands and the pinned NanoDa installation are documented
in the package READMEs and the [CI workflow](.github/workflows/blob-tree-proofs.yml).

Mechanical verification does not certify the network-model correspondence,
novelty, or peer review. Those limits are preserved in each metadata file.

