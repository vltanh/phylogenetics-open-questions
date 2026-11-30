# Cross-block alignment diagnostics: a literature resolution and exact audit

**Question:** `misof2009.5` (Misof and Misof, 2009).

**Status: Claimed — literature-resolved implementation question.**

The requested hypothesis-driven comparison of two internally aligned groups already exists. The official **ALISCORE v2.0 manual, last updated 22 February 2012, §2.8**, documents `-o` for comparisons between a designated taxon group and its complement. **AliGROOVE (2014), equations (1)–(2)** scores relationships using cross-group averages. This directory credits that existing answer and adds an elementary aggregation audit; it does **not** claim a newly discovered biological method or theorem priority.

- [Draft paper](docs/paper.pdf), with [LaTeX source](docs/paper.tex).
- [Literature and repository audit](RESEARCH.md), including the screened neighboring questions.
- [Full alignment-quality selection audit](SELECTION.md), including prior-work exclusions and research priorities.
- [Verification record](VERIFICATION.md) and [Palomar handoff](SUBMISSION.md).

## Exact statements

All numbered paper claims have matching Lean targets. The main conclusions are:

1. Selecting `A × B` removes every within-block comparison. Internal alignment scores cannot dilute the selected mean.
2. If all within-block scores are `+1` and all cross-block scores `−1`, the global all-pairs mean and standard median are negative exactly when `(a − b)² < a + b`. For one taxon against any `b ≥ 3`, both global summaries miss unanimous negative cross scores. At `b = 4`, the mean is `1/5` and the median is `1`.
3. A raw cross mean is invariant under **arbitrary independent class replication** exactly when all class-pair scores are identical. One extra copy of each row, each column, and each row–column pair suffices to test this property.
4. Giving each of the `m_i n_j` copies of a class pair weight `1/(m_i n_j)` preserves the original class mean for every positive integer multiplicity. This is an explicit reference-utility extension, conditional on equal scores across declared copy pairs.

These are deterministic score statements. Negative profiles do not certify true homology errors, and positive profiles do not establish a correct phylogeny. No independence or statistical calibration of pair comparisons is assumed or proved.

## Using the reference utility

The input contains two disjoint taxon lists and **externally computed** pair-profile scores. The script does not reproduce the published Monte Carlo scorer. Scores are exact integers or rational strings, with equal profile lengths. Every cross pair must be supplied; optional within-block pairs are ignored. The proofs and utility cover exhaustive `A × B` aggregation, with Monte Carlo scoring and any random pair selection/subsampling in the original programs left external.

```sh
python3 checks/cross_block.py examples/profiles.json
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The output reports the ALISCORE-style standard median and the arithmetic mean separately. The example has six selected comparisons and two ignored within-block profiles. Optional `classes` enable inverse multiplicity correction only after the script verifies that all supplied copy-pair scores for a given class pair agree. Thus a declared cluster of merely similar sequences is not silently treated as an exact score clone.

For the original ALISCORE workflow, provide an alignment containing only the two desired groups and name one group with `-o`. The manual documents the option; program-specific preprocessing, including duplicate handling, remains part of the original software.

## Formalization and review status

The project pins Lean and Mathlib to `v4.37.0-rc1`, with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The independent Challenge and Solution use identical definitions and theorem signatures; the Solution replays all **25** proofs from the library. Only the Challenge contains intentional proof holes.

**Lean is source-reviewed and uncompiled.** Static correspondence checks and exact Python checks pass. Lean's kernel, runtime axiom inspection, Comparator and NanoDa were not run. The archive is prepared for Palomar validation and submission; it has not been externally submitted or accepted.

## Attribution

- Misof and Misof (2009): [doi:10.1093/sysbio/syp006](https://doi.org/10.1093/sysbio/syp006).
- Misof and Kück, official [ALISCORE v2 manual](https://bonn.leibniz-lib.de/dateien/atoms/files/aliscore_v.2.0_manual_0.pdf), especially §§2.8, 3.6, 3.8.
- Kück et al. (2014), AliGROOVE: [doi:10.1186/1471-2105-15-294](https://doi.org/10.1186/1471-2105-15-294).

The user directed this audit. OpenAI Codex wrote the research note, implementation, Lean drafts, and packaging; another agent reviewed the mathematical statements and relevant Lean source. No human expert endorsement is claimed. Files are under the repository's Apache-2.0 license; no legacy program source is vendored.
