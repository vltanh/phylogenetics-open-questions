# Selection and duplicate audit

Audit date: 29 November 2026 (America/Chicago). Repository base:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The requested family contains **22 questions, 20 theoretical**. Screening examined
the catalogue and draft list, all **308 fetched remote refs** (including the HEAD
alias), reachable file histories and commit messages, and the titles/bodies of
**286 open and closed pull requests** returned by the paginated GitHub API.
Negative search results mean no matching prior attempt was found in those sources;
they do not cover unpublished work or prove novelty in the literature.

## Excluded as already worked on or answered

| Question | Evidence | Decision |
| --- | --- | --- |
| `moulton2004.2` | [PR #18](https://github.com/vltanh/phylogenetics-open-questions/pull/18), `moulton2004.2-tuffley-lower-bounds` on `geometry-verified-results-20261129` | Already worked on; exclude despite its age and attractive algorithmic target. |
| `moulton2004.3` | [PR #33](https://github.com/vltanh/phylogenetics-open-questions/pull/33), `moulton2004.3-forest-upper-constraints` on `research/geometry-next-20261129` | Already worked on; exclude. The Mobius-function part was already answered by Gill et al. (2008), Corollary 3.2. |
| `moulton2004.4` | [Gill et al. 2008](https://doi.org/10.1016/j.aam.2006.07.007) establishes regularity; [Stadnyk 2022](https://doi.org/10.1016/j.aam.2021.102311) studies non-shellability | Answered in literature; exclude. |
| `garba2021.1`, `lueg2024.3` | `lueg2024.3-wald-geodesics-at-disconnection` on `main` | Already worked on; exclude. |
| `lueg2024.4` | `lueg2024.4-wald-topological-cone` on `main` | Already worked on; exclude. |
| `lueg2024.5` | `lueg2024.5-wald-whitney-regularity` on `main` | Already worked on; exclude. |
| `lueg2024.7` | [PR #85](https://github.com/vltanh/phylogenetics-open-questions/pull/85), `lueg2024.7-bounded-three-taxon-curvature` | Already worked on outside main; exclude. |
| `garba2021.4`, `garba2021.7` | Catalogue kind is experimental | Outside this theoretical pass. |

## Unworked candidates and priority

Age was considered first among feasible problems; the oldest precise combinatorial
questions were excluded by the duplicate audit. The remaining 2000/2004 prompts
are broad research programs with substantial known algebraic or probabilistic
answers. Repackaging those results would not meet the requested novelty standard.
Three distinct 2021 problems were therefore assigned to parallel agents. The
ordering below reflects the mathematical results that emerged, not a claim that
one field is intrinsically more important.

| Priority | Question | Why pursue or defer |
| --- | --- | --- |
| 1 | `garba2021.6` | An exact family of genuine tree-data means with nonunique projections directly determines whether the proposed statistic is single-valued. The 2021 paper already notes nonuniqueness for arbitrary ambient targets; that observation is credited. |
| 2 | `garba2021.3` | A rigorously quantified obstruction to the original symmetrized successive-projection scheme would affect its use as a geodesic solver. The 2024 straightening algorithm is a different method. |
| 3 | `garba2021.2` | The Gaussian part was solved by [Lueg et al. 2024, Theorem 4.2.1](https://doi.org/10.1112/jlms.12893). The remaining discrete problem motivates an all-taxa positive-path approximation certificate. |
| Defer | `kim2000.1` | Tensor/flattening structure is substantially developed by [Allman--Rhodes 2008](https://doi.org/10.1016/j.aam.2006.10.002) and related equivariant-model work. A general account of estimation geometry across taxon counts is broader than that algebraic answer; no new closure was established in screening. |
| Defer | `kim2000.2` | Single-tree identifiability and mixture mimicking are already known. The unrestricted all-model prompt has no sufficiently precise new criterion selected in this pass. See [Allman--Rhodes 2006](https://doi.org/10.1089/cmb.2006.13.1101), [Matsen--Steel 2007](https://doi.org/10.1080/10635150701627304), and [Rhodes--Sullivant 2012](https://doi.org/10.1007/s11538-011-9672-2). |
| Defer | `kim2000.3` | General-model ideal generators and exact stochastic images are separate issues. Important local and semialgebraic answers are known, including [Allman--Rhodes--Taylor 2014](https://doi.org/10.1137/120901568). No model-specific unsolved generator problem with a concrete advance was selected. |
| Defer | `moulton2004.1` | The edge-product/Markov-process connection is the subject of the original paper and later [probabilistic distances](https://doi.org/10.1093/sysbio/syx080) and [information geometry](https://doi.org/10.1007/s00285-021-01553-x). Its broad further-work wording does not specify one theorem whose complete resolution can be claimed. |
| Defer | `garba2021.5` | Intrinsic mean existence, computation and uniqueness require different arguments. Existing 2024 mean computations are credited; nonuniqueness of projected ambient means does not settle intrinsic mean uniqueness. |
| Defer | `lueg2024.1`, `lueg2024.2`, `lueg2024.6`, `lueg2024.8` | These newer global geodesic/curvature questions remain plausible follow-ups. No complete new argument was established during screening; avoid extrapolating the present results to them. |

## Literature procedure and verification boundary

Primary sources inspected include the 2021 and 2024 articles and the later author
survey [On the wald Space for Phylogenetic Trees](https://www.uni-goettingen.de/de/document/download/e1a4b7f3b55fcb5f0f2960581eb4a9f1.pdf/Wald_geodesics-final.pdf).
Searches included exact question IDs and titles, discrete Fisher/Hellinger Wald
geodesics and completion, symmetrized/successive projection convergence,
projected/extrinsic Wald means, nonuniqueness, the Tuffley poset and the older
algebraic-statistics papers. Each question directory records its more specific
literature and proof audit.

Each PR adds only its own question directory. Source-reviewed Lean drafts,
mathematical claims, standard background interfaces, numerical checks, and
remaining proof gates are stated separately. No Palomar submission or successful
Lean/Comparator/NanoDa execution is implied by the package layout.

## Publication-time duplicate recheck

Before preparing the PRs, the remote was fetched again: `origin/main` remained
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, and **336 remote refs** were present.
The latest 100 PR descriptions, through **PR #301**, were checked against the
initial 286-PR audit; none contained an attempt on `garba2021.2`,
`garba2021.3`, or `garba2021.6`. A second reachable-history path search for those
three question IDs likewise returned no tracked draft. This check supplements
the initial search rather than changing its date or coverage claim.
