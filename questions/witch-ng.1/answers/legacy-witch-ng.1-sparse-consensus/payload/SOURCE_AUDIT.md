# Sources and prior-work audit

Audit date: 29 November 2026. Searches used both available web engines and the
original papers, author-hosted material, and the current official source tree.
The absence of an identified successor is a bounded search result, not a proof
of publication priority.

## Original question

`witch-ng.1`, Liu and Warnow (2023), Section 7: further speed up WITCH-NG's
consensus DP, for example with optimized Smith–Waterman variants.

- Paper: <https://doi.org/10.1093/bioadv/vbad024>.
- Official source revision:
  <https://github.com/RuneBlaze/WITCH-NG/tree/301643d86d5eca66d294ac8a2dc2dd119fa3ef42>.
- The source was last pushed on 18 April 2024 at audit time. Its `matching.rs`
  compresses both coordinate axes but still allocates dense score/back arrays.
- `adder.rs` aggregates `p_h * chars_cnt[h,column]`. `score_calc.rs` calculates
  HMM-size-adjusted probabilities, then selects ten without selected-set
  renormalization. Unsupported/nonpositive cells cannot take a diagonal.

## Existing answers and attribution

| Source | What it already establishes | Relation to this package |
|---|---|---|
| Liu–Warnow 2023, DOI above | Exact polynomial consensus DP replacing WITCH's GCM heuristic | The central algorithmic request in `witch.4` was already answered; not a new claim here |
| Hunt–Szymanski 1977, <https://doi.org/10.1145/359581.359603> | Sparse LCS parameterized by supported matches | Sparse matching paradigm is prior work |
| Eppstein–Galil–Giancarlo–Italiano 1992, <https://doi.org/10.1145/146637.146650> | Sparse DP for sequence problems | Weighted sparse chaining and Bellman machinery are prior work |
| Fenwick 1994, <https://doi.org/10.1002/spe.4380240306> | Binary indexed tree | Data structure is prior work |
| Official WITCH-NG `src/matching.rs` at the pinned revision | Compressed dense grid, diagonal/up/left ties | Concrete implementation replaced by the proposed module |

The proposed contribution is the WITCH-NG-specific scoring/interface audit and
boundary selector preserving its exact traceback convention in sparse storage.
Searches did not identify a published sparse WITCH-NG replacement. That wording
does not claim the boundary selector is historically new in all alignment or
dynamic-programming literature.

## Search record and adjacent questions

Queries included `WITCH-NG sparse alignment algorithm`, `WITCH-NG sparse`,
`WITCH consensus 2025 alignment`, `HMMerge 2025 2026 alignment`,
`EMMA realignment alignment Shen`, `regressive m-ary guide tree alignment`, and
weighted increasing-chain/sparse-DP searches. WITCH, WITCH-NG, EMMA, HMMerge,
Recursive MAGUS, and the regressive-alignment source papers were inspected.

- WITCH's consensus replacement (`witch.4`) is centrally resolved by WITCH-NG.
- HMMerge's merged topology, EMMA's query-only homology recovery, and MAGUS's
  compact backbones have broader modeling/empirical objectives. We did not turn
  generic coverage or Markov-chain lemmas into purported solutions of them.
- Garriga et al. (2019), <https://doi.org/10.1038/s41587-019-0333-6>, explicitly
  propose m-ary clustering and alternative representatives. No directly matching
  resolved theorem was identified; alignment-accuracy effects remain empirical.
- Recursive MAGUS (2021), <https://doi.org/10.1371/journal.pcbi.1008950>, asks for
  compact backbones and genome-length sequences. These were not selected for
  a quick theorem because covering proxies alone do not establish alignment accuracy.
- EMMA (2023), <https://doi.org/10.1186/s13015-023-00247-x>, documents missed
  query-only homologies in HMM addition and requests further query realignment.
  A generic multiple-alignment hardness statement would not answer that request.

## Repository exclusion audit

Root audited main revision `0960bcc7ac47dc7e28b8be676aaefecac5665507`, 309 remote
references (root trees and commit messages), and 286 all-state PR titles/bodies.
No existing directory, branch, or PR for `witch-ng.1` was identified at selection.
The final push audit may supersede these counts. This package changes only its
own question directory and does not claim another question's result.

## Remaining priority limitations

The general sparse algorithm has longstanding precedents. Full citation chasing,
independent expert priority review, and implementation testing against real
HMM weight maps remain open. The PR must retain the explicit attribution and
Partial status.
