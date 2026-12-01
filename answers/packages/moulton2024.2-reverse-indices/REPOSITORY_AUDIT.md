# Repository overlap and selection audit

**Selected question:** `moulton2024.2`. **Audit date:** 29 November 2026 (America/Chicago).

Base main was [`0960bcc7ac47dc7e28b8be676aaefecac5665507`](https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507); the coordinating agent rechecked that main remained at that commit before this contribution. The [catalogue](https://github.com/vltanh/phylogenetics-open-questions/blob/0960bcc7ac47dc7e28b8be676aaefecac5665507/questions.tsv) identifies the problem as a theoretical further-work question in Phylogenetic diversity, from Moulton–Spillner–Wicke (2024), Section 8.

## Searches before selection

The coordinating agent performed the following read-only searches across all PR states and the base tree:

| Search | Outcome |
| --- | --- |
| GitHub PR exact query `"moulton2024.2"` | No result. |
| GitHub PR topic query `"split" "cluster" "reverse"` | No result. |
| `git grep 'moulton2024\.2\|disintegration'` at the base, excluding `questions.tsv` | No result. |
| Remote-head snapshot containing 408 advertised branches | No `.2` question identifier or corresponding candidate branch was found. |

The branch snapshot was taken during this session by the parallel literature scout. Branch-name inspection cannot rule out relevant content stored under unrelated names. Earlier broad main-tree and PR searches also covered `moulton2024`, `phylogenetic diversity`, `diversity`, `Pauplin`, and `split diversity`. The targeted queries above were repeated for this question after it became the next candidate.

## Why this question was selected

The exact catalogue family contains theoretical questions from 2024; older rows in that family are experimental. Older adjacent diversity questions were considered first. `mccoy2013.1` already had PRs #7/#62/#67, `nipperess2013.1` had #138/#161, and `nipperess2013.2` had #160, so they were excluded. A bounded attempt at `bordewich2020.15` produced no new complete argument. The Coronado exchange question was also deferred after its broader optimization direction was found addressed by [PaNDA](https://doi.org/10.1177/15578666261481955) and no new exact exchange result emerged.

This question was selected during continuation after work on distinct Moulton questions `.5`, `.7`, and `.8`. Those contributions concern equality of indices, circular Pauplin parameterization, and positivity obstructions respectively; none supplied the reverse construction, signed fiber characterization, or positive affine obstruction developed here. The current directory does not relabel those earlier results as a solution of `.2`.

An all-state GitHub search for the exact catalogue ID found only [#447](https://github.com/vltanh/phylogenetics-open-questions/pull/447). Adjacent results concern [nonnegative circular Pauplin rows](https://github.com/vltanh/phylogenetics-open-questions/pull/292), [positivity for specific split bases](https://github.com/vltanh/phylogenetics-open-questions/pull/321), [FP–ES coincidence](https://github.com/vltanh/phylogenetics-open-questions/pull/297) and [unrooted Pauplin–FP bounds](https://github.com/vltanh/phylogenetics-open-questions/pull/446). The inverse construction follows directly from a supplied cut-matrix right inverse.

## Change boundary

This contribution adds one directory for one question. It follows `fischer2025-perfect.3-fixing-taxon-extremum` for the paper, Lean draft, checks, and Palomar package. It does not change the catalogue or another question's files. The bounded negative searches above provide selection evidence, not a guarantee against unpublished, unindexed, or differently named prior work. Literature attribution is in [LITERATURE_AUDIT.md](LITERATURE_AUDIT.md).
