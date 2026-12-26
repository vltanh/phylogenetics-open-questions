# Selection and previous-work screen

Screened on 2026-11-29 against `questions.tsv` at main commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The catalogue contains **67 theoretical questions** in the exact family
`Scalable alignment`: 60 open, three partial, and four solved at that revision.
Only unattempted questions were eligible for this round. Catalogue status alone
was not treated as evidence that an old further-work proposal remains unsolved.
Primary papers and relevant later work were checked separately.

## Priority

This package is priority **2**, question **`grasso2004.2`** (2004).

> Replace POA's fixed pairwise residue scoring matrices, which become inappropriate (and yield spurious alignments) for PO-MSA versus PO-MSA alignment, with scoring statistics that handle partial order branching properly, such as profile or information-theoretic scoring.

Source: [Combining partial order alignment and progressive multiple sequence alignment increases alignment speed and scalability to very large alignment problems](https://doi.org/10.1093/bioinformatics/bth126), Discussion, p. 1554.

| Priority | Question | Reason for selection | Intended deliverable |
| --- | --- | --- | --- |
| 1 | `paralign.4` (2001) | Oldest precise algorithmic target with a tractable worst-case analysis | Exact best-band score and a sharp limit on uniform retained-score guarantees |
| 2 | `grasso2004.2` (2004) | A representation issue that affects an unrestricted family of branching profiles | Exact fidelity test and constructive path-distribution repair |
| 3 | `papara.3` (2011) | A concrete scoring proposal with consequences for downstream placement | Exact erasure/retention classification and a coherent scoring alternative |

The three questions were assigned to separate research agents concurrently.
This is a priority ordering within the selected batch, not a claim that the
catalogue's other questions are less important. Broad requests for new hardware,
benchmarking, or complete joint indel/phylogeny methods were not substituted for
these narrowly testable theoretical targets.

## Prior work excluded

The initial screen inspected the default branch, remote branch names, all-state
GitHub pull-request searches for alignment, and exact searches for `paralign`,
`grasso2004`, `blackshields2010`, `papara`, and `paten2009`. The exact searches found
no prior pull request for any selected question. Earlier conversation context
was also checked. The branch and PR screen is a dated snapshot; it is not an
exhaustive certification against unpublished work.

Previously attempted alignment questions excluded from this batch include:

- `sate-ii.1`, `ukkonen1985.1`, `kobayashi1998.2` (PR #17).
- `gusfield1993.1`, `akutsu2000.2`, `zhai2017.7`, `zhai2017.2`,
  `waterman1984.1`, `kececioglu1993.5` (PRs #28 and #31).
- `pevzner1992.2` (PR #43), `ravi1998.2` (PR #52), and
  `allison1994.3` (PR #53).
- `gramm2003-consensus.27` (PR #72) and `corpet1988.1` (PR #75).

PRs are in [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions/pulls).
Published background and the limits of the present result are documented in
this package's source notes and paper. Established banding, Markov factorization,
probabilistic-automata, and dynamic-programming techniques are not themselves
claimed as new.

## Completion standard

Each question has its own directory and separate PR. The paper, concrete Lean
statements, independent Challenge/Solution, executable checks, and submission
metadata are reviewed together. Lean compilation is intentionally omitted under
the task instruction; these are source-reviewed proof drafts, not kernel-checked
proofs. No external Palomar submission or acceptance is claimed.
