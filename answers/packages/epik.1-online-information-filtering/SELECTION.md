# Question selection — alignment-free placement, 30 November 2026

Checked the catalogue `questions.tsv` blob `07a767ade1c4ef0f7ec40269fc426064d3d2d1f1`. It has 50 alignment-free placement entries, of which 34 are theoretical. Previously published in this workstream: `rappas.3` PR #363 (Partial), `balaban2022.6` #367 (Claimed), `romashchenko2023.1` #369 (Claimed), `romashchenko2023.2` #453 (Claimed), `balaban2022.2` #457 (Claimed). These PRs were open and mergeable when this continuation began.

## Prioritization

| Candidate | Decision |
|---|---|
| `epik.1` (2023) | **Selected**: direct practical algorithm question; exact early filtering of MI without all branch-specific word scores, with a proof of EPIK ranking preservation. No prior attempt found by the bounded repository PR search. |
| `rappas.3` (2019) | Existing PR #363 already proves a strong information-loss separation, but still requires known coordinates/parameters. Avoid duplicating its question in a second PR. |
| `rappas.2` (2019) | Weighted approximate matching for gaps and alignment uncertainty is mature general prior art. No specific new biological guarantee established in this pass. |
| `app-spam.1` (2021) | Existing dissertation discusses combining heuristics; needs full thesis audit before claiming novelty. Deferred. |
| `skmer.3` (2019) | Stronger and harder: a coverage lower bound requires the literal unordered-read, coverage-estimation and repeat model. A simplistic Bernoulli-locus argument would not answer the authors. Deferred. |
| `rachtman2022.1` (2022) | A full convergence rate needs a joint read-depth/genome/sketch regime and Skmer's coverage estimator; deferred. |
| `epik.2` (2023) | Huge-reference scalability is more implementation-dependent and would require a distinct data structure/benchmark, deferred. |

Historical repository audit was done in the previous session and recorded 440 remote branch heads and 13,060 historical text blobs. This continuation also queried **all-state** PR search terms `epik`, `informativeness`, `rappas.2`, `app-spam.1` and `skmer.3`; only the existing family PRs were returned, none for `epik.1`. This is a bounded negative search, not a universal novelty certificate.
