# Source and prior-work audit

Audit date: **2026-11-29 (America/Chicago)**. Novelty assessment is provisional.

## Catalogue and repository

- Original question: `dialign-p.1`, **Scalable alignment**, theoretical,
  Schmollinger et al. (2004), Results and conclusion, p. 5.
- Objective: further parallelization of fragment sorting and consistency
  calculations during multiple-alignment assembly.
- Base main commit: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
- The parent audit fetched all origin refs: **309 remote refs**, including
  `origin/HEAD`. It inspected each root tree and searched all-ref commit messages
  for the **67 theoretical Scalable alignment question IDs**.
- It fetched the complete all-state PR collection, pages 1–3 at 100/page:
  **286 PRs**, and searched full titles and bodies for the scalable question IDs.
- No existing directory, commit-message target, or PR for `dialign-p.1` was found.
  Prior scalable-alignment selection files in PRs **115, 117, and 136** were read.
  Excluded earlier work includes `paralign.4` (PR 117, band loss) and
  `grasso2004.2` (PR 136, faithful branch profiles), as well as the recorded
  `papara.3` and `sate-ii.1` efforts.

This is a reproducible scope record, not proof that no unpublished or unindexed
work exists. The main catalogue was not modified by this package.

## Primary sources and what they establish

| Source | Relevant established result | Implication here |
| --- | --- | --- |
| [Schmollinger et al. 2004, DIALIGN P](https://doi.org/10.1186/1471-2105-5-128), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC520757/) | Greedy assembly and polynomial consistency-frontier updates; p. 5 proposes further parallel consistency work. | Original question and membership-in-P context. |
| [Abdeddaïm–Morgenstern 2001, GABIOS-LIB](https://doi.org/10.1007/3-540-45727-5_1), [author PDF](https://gobics.de/burkhard/papers/jobim.pdf) | A set-theoretic consistency framework and faster consistency calculations preserving the greedy output. | The consistency machinery and exact-output objective are established prior work. |
| [Morgenstern et al. 2006, user-defined anchors](https://doi.org/10.1186/1748-7188-1-6), section “Multiple alignment with user-defined anchor points” | Six anchor fields include user-defined score; strong anchors enforce equality; inputs are accepted in descending score order when consistent. | The constructed priorities belong to a documented input mode, rather than requiring an unproved statistical-score realization. |
| [Subramanian–Kaufmann–Morgenstern 2008, DIALIGN-TX](https://doi.org/10.1186/1748-7188-3-6), §2.2 | Weighted pairwise conflict graph and vertex-cover approximation, with explicit acknowledgement of higher-order conflicts. | We claim neither the use of conflict graphs nor general reduction of alignment consistency to pairwise conflicts. Our gadget realizes arbitrary graphs with no additional higher-order restrictions. |
| [Corel–Pitschi–Morgenstern 2010, min-cut consistency](https://doi.org/10.1093/bioinformatics/btq082), [author PDF](https://gobics.de/burkhard/papers/corel_10.pdf) | A graph-based local-multiple-similarity construction and user-weighted anchor use. | Another substantial prior graph-based approach, distinct from exact ordered acceptance complexity. |
| [Cook 1985, taxonomy](https://doi.org/10.1016/S0019-9958(85)80041-3), [author PDF](https://www.cs.utoronto.ca/~sacook/homepage/taxonomy.pdf) | P-completeness of the lexicographically first maximal clique problem; complementing gives the independent-set form. | Source hardness, not a new result of this package. |
| [Greenlaw–Hoover–Ruzzo 1995](https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf), Theorem 7.1.2 | Explicit ordered greedy independent-set membership statement, P-complete under NC1 reductions. | Precise published problem reduced to anchor acceptance. |

No literature result found in this audit settles the stated exact length-two
anchor-acceptance boundary. Existing practical speed improvements and alternative
alignment heuristics do not settle that classification. Conversely, this
classification does not solve the original practical speedup request.

## Search queries and outcome

Primary-source discovery used both search engines and followed full-text links.
The targeted novelty searches included:

```text
"DIALIGN" "P-complete"
"multiple sequence alignment" "P-complete" greedy
"fragment" "alignment" "P-complete"
"alignment" "P-completeness" greedy sequence
"greedy" "consistency" "sequence alignment" parallel complexity
"DIALIGN" "lexicograph"
"Greedy Alignment of Biological Sequences" parallel
"GABIOS" "parallel"
"greedy" "sequence alignment" "independent set"
"lexicographically first maximal independent set" P complete Cook
```

These searches returned the cited DIALIGN/GABIOS/conflict-graph literature and
general greedy-independent-set hardness, but no direct earlier P-completeness
theorem for this literal length-two anchor model. A search failure is not proof
of novelty; publication-priority and expert review remain outstanding.

## Older candidates screened out before selection

- `paralign.4`: already treated in this repository (PR 117), so excluded.
- `grasso2004.2`: already treated (PR 136), so excluded; adjacent profile-node
  fusion questions risk repeating that work.
- `lagan.3`: the broad request to handle rearrangements was directly addressed by
  [Shuffle-LAGAN, Brudno et al. 2003](https://doi.org/10.1093/bioinformatics/btg1005).
- `paralign.5`: the broad SIMD speed/sensitivity objective has strong later
  solutions, notably [DIAMOND 2021](https://doi.org/10.1038/s41592-021-01101-x).
  That work also provides frameshift-aware translated search relevant to
  `paralign.3`, although it is not a ParAlign-specific modification.
- `grasso2004.1`/`.4`: principally integration/guide-tree engineering objectives;
  the old question wording alone is insufficient evidence of an unsolved theorem.

`dialign-p.1` was selected because it dates to 2004, was untouched in the
repository audit, and admits a concrete, unrestricted hardness characterization
closely tied to the authors' exact-output parallelization objective.
