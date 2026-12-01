# Phylogenetic diversity selection audit

Audit date: 2026-11-29 (America/Chicago).
Base: vltanh/phylogenetics-open-questions main at
0960bcc7ac47dc7e28b8be676aaefecac5665507.

## Scope and priority

The exact `Phylogenetic diversity` family contains theoretical questions only from
2024 (Coronado et al. and Moulton et al.). The 1992 and 2018 rows are experimental,
so they were not selected for this theoretical task. Older diversity questions in
adjacent families were checked first for overlap and tractability.

- `mccoy2013.1`: already approached, PRs #7, #62, #67; excluded.
- `nipperess2013.1`: already approached, PRs #138, #161; excluded.
- `nipperess2013.2`: already approached, PR #160; excluded.
- `bordewich2020.15`: weakly compatible split diversity optimization, posed in
  the 2019 seminar report published in 2020, with algorithmic background in
  Spillner--Nguyen--Moulton (2008). No prior repository result found. General
  split-system NP-hardness and circular-system algorithms do not settle weak
  compatibility. No new complete argument established in the bounded selection
  pass; deferred rather than relabeling an existing circular algorithm as new.
- `coronado2024.1`: specific optimal-set greedy exchange question. The broader
  bounded-level optimization objective is addressed by Holtgrefe et al. (2026),
  PaNDA, DOI 10.1177/15578666261481955. That prior algorithm is credited; it is
  not presented as a new result.
- `moulton2024.7`: selected for a possible full existence/parameter description
  for nonnegative generalized Pauplin indices on circular split systems.
- `moulton2024.5`: selected for structural equality/ordering criteria extending
  Fair Proportion versus generalized Equal Splits to arbitrary cluster systems.

## Repository searches

The main tree was searched beyond the catalogue for the exact question IDs,
`moulton2024`, `coronado2024`, `Pauplin`, `rPSD`, and `weakly compatible split`.
No candidate hit occurred. All 307 advertised remote branch names were captured
and checked for question identifiers and diversity-related terms. GitHub PR
searches covered all states, with exact candidate identifiers, author keys,
`phylogenetic diversity`, `diversity`, `Pauplin`, `rPSD`, `split diversity`, and
`equal splits`. These found the excluded prior work above but no work on the
selected questions. Exact candidate-ID searches were repeated individually.

This is a bounded, reproducible negative search, not a certificate that no
unindexed branch, unpublished work, or prior result exists. Each question's
separate literature audit states what its sources actually establish.

## Source anchors

- Catalogue: https://github.com/vltanh/phylogenetics-open-questions/blob/0960bcc7ac47dc7e28b8be676aaefecac5665507/questions.tsv
- Reference layout: `fischer2025-perfect.3-fixing-taxon-extremum/` at that base.
- 2019 seminar question, report Section 3.6 p.140:
  https://doi.org/10.4230/DagRep.9.10.134
- 2008 split diversity algorithms:
  https://doi.org/10.1109/TCBB.2007.70260
- Moulton--Spillner--Wicke, Sections 6--8:
  https://doi.org/10.1007/s11538-024-01332-x
- Coronado--Riera--Rossello, Section 4, Remark 4 and after Proposition 4:
  https://doi.org/10.1007/s00285-024-02142-4
- Holtgrefe et al. (2026), PaNDA:
  https://doi.org/10.1177/15578666261481955

## Verification terminology

`Claimed` denotes a mathematical claim to resolve the stated question, pending
review; it does not mean externally accepted or kernel-verified. `Partial`
denotes a precise narrower result with the original remaining question stated.
For this package the finite Lean targets are now kernel-checked: pinned compilation, all 32 target audits, both Comparator kernels and the enforcing complete 284-declaration audit pass. Prepared Palomar packages have not been externally submitted.

## Integration refresh, 1 December 2026

The historical base and remote-head counts above describe the original selection snapshot. The integration review rechecked the current canonical catalogue and packages: this is the only draft attached to `moulton2024.7`, and no duplicate complete circular existence/parameter-count answer was found. The immutable original PR snapshot is retained separately in the repository.
