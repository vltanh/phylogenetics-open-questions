# Selection and prior-work screen

Screened on 29 November 2026 against `questions.tsv` and `drafts.tsv` at
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, existing question directories,
exact-question-ID GitHub PR searches, and earlier project records.

The requested family is **gene-tree / Ancestral state and sequence
reconstruction**. Experimental entries and completed entries were excluded.
An empty PR search is evidence about this repository, not proof of worldwide
novelty. Primary-source searches were also used for the chosen questions.

## Priority order

| Priority | Question | Reason for selection | Scope being pursued |
| --- | --- | --- | --- |
| 1 | `maddison1995.1` | Oldest concrete algorithmic question with an identifiable remaining branch-reconstruction component. | Exact joint laws of optimal endpoint-pair support, possible/forced branch changes, and score. Existing score-distribution algorithms are credited. |
| 2 | `zhang2010.1` | A precise 2010 accuracy assertion admits explicit analysis and sharper limits. | The authors' binary comb resolution, sharp finite error and a temporal-comb saturation criterion. A multifurcating star is a different estimator. |
| 3 | `moutet2025.2` | Recent, but offers an unrestricted characterization with a usable reconstruction rule. Replaces a candidate excluded for prior work. | Affine deletion-only costs in a sharp universal parameter region; general affine optimization outside that region and insertions remain open. |

Each selected question has a separate directory and PR. The other packages are
independent deliverables, not dependencies of this one.

## Exclusions and switches

- `gascuel2010.1` was investigated first, then excluded after locating Heyang
  Li's *Ancestral Reconstruction: Comparing Majority Rule with Parsimony*,
  Theorems 2.0.2 and 2.0.3. The report explicitly proves the Yule-parsimony
  monotonicity conjecture for the informative regime `rho < 1/6`. This session
  does not present that theorem as a new result or claim to have independently
  completed an audit of the report's geometric argument.
  Source: <https://www.math.canterbury.ac.nz/bio/downloads/files/mathHonoursProjectpaperTLi.pdf>.
- `li2008.1`, the Herbst accuracy/support questions, `patro2012.1`, and
  `roch2021.1` were excluded because existing directories or earlier PRs already
  contain work on them. This includes partial attempts, not just completed
  results.
- The broad Yang 1995 model-development and testing directions were not chosen
  ahead of a precise remaining theorem. Their age alone does not establish that
  the original research program remains unsolved after later methodological work.
- A score-only solution to `maddison1995.1` was rejected: later work already
  computes parsimony-score distributions. The manuscript must distinguish the
  branch-pair-support extension from those prior algorithms.
- For `moutet2025.2`, the initial idea of simply replacing unit gap costs by
  affine edge weights was rejected. Actual deletion length counts residues
  present in the parent, so ancestral deletions affect descendant costs. The
  retained result uses an explicit event-count inequality and a telescoping
  length identity instead. A general polynomial-time affine solver was not
  established.

## Review convention

New mathematical conclusions are research drafts. Lean proofs are reviewed as
source and checked for statement/definition synchronization; Lean compilation,
kernel verification, Comparator and NanoDa are not run in this session.
Submission files are prepared, not submitted. Detailed evidence and any
unformalized boundaries belong in each package's own verification record.
