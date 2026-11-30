# Identifiability research: selection and scope

This round starts from `main` at `0960bcc7ac47dc7e28b8be676aaefecac5665507`
and the theoretical questions in `questions.tsv`. The requested `random-notes/`
prefix is absent in this repository; the reference layout is
`fischer2025-perfect.3-fixing-taxon-extremum/` at the root.

## Selection

Three agents pursue separate questions. The order below reflects the age of
the source question and whether a concrete characterization or reconstruction
argument was available after checking the source.

| Question | Source year | Selected direction | Boundary |
| --- | ---: | --- | --- |
| `evans2004.2` | 2004 | Sharp branch-length identified sets and inverse conditioning under a rate second-moment bound | The moment bound is supplied; full joint inference from an unknown phylogeny remains open. |
| `matsen2008.2` | 2008 | An exact two/four-point star-mixture projection, constructive separation, and obstructions invisible in proper marginals | A full unrestricted H-description for all taxa is not claimed. |
| `francis2018-identifiability.3` | 2018 | Identifiability with independent switching probabilities through a symmetric hidden Markov model | Published graph bridges require a known mutation parameter; vertex-specific rate assignment and the phylogenetic half-rate locus remain open. |

All three Lean packages build at their pinned versions. Each verification record
identifies the formal statements, the dependency audit and the independent
arithmetic checks.

## Existing work excluded

The open PRs were inspected before choosing these tracks. PR #16 already covers
positive filtered-model fibres, six-taxon root tests, and joint distance-network
recovery. PRs #10, #13, #20, #24, and #25 contain adjacent filtered, clade,
network-distance, inheritance-moment, and coalescent results. This round does
not repackage those results.

The main branch also already contains the covarion, gamma/invariant-site, and
pairwise rate-calibration projects. Those are not new results of this round.

## Oldest track checked and parked: Kruskal (1977)

Source: J. B. Kruskal, *Three-way arrays: rank and uniqueness of trilinear
decompositions, with application to arithmetic complexity and statistics*,
Linear Algebra and its Applications 18 (1977), 95–138,
[DOI](https://doi.org/10.1016/0024-3795(77)90069-6).
The [author-corrected scan](https://three-mode.leidenuniv.nl/pdf/k/kruskal19771984laa.pdf)
includes the 1984 errata. Printed pages 100–102 and 109–110 were checked; the
last two are together on PDF page index 10.

`length(X)` means the number of active multiplications needed to evaluate a
bilinear map. It is not tensor rank. The standard tensor substitution argument
therefore does not answer `kruskal1977.3`. No new arithmetic-circuit lower bound
was established in this round.

The literal statement behind `kruskal1977.4` drops nondegeneracy but retains
the term `I-M`. A zero tensor with `M<I` immediately violates that literal
inequality. A nonzero one-product bilinear map padded with unused input
coordinates also violates it: with `I>=3` and `M=1`, a full-rank row can
annihilate the only used direction, whereas the proposed lower bound is
`I-1>1`. This is a source-statement defect, not a resolution of the intended
nondegenerate circuit-complexity question. The catalogue rows are not marked
solved on that basis. The agent moved to the independent-switching problem.

## Attribution checks

For `evans2004.2`, the source means the **functional inverse** of the Laplace
transform, not inversion of the transform to reconstruct a measure. The
classical sharp two-moment transform bound must be credited to Eckberg,
*Sharp Bounds on Laplace-Stieltjes Transforms, with Applications to Various
Queueing Problems* (1977),
[DOI](https://doi.org/10.1287/moor.2.2.135). The present direction concerns its
exact inverse identified set, attaining distributions, and conditioning in
phylogenetic calibration.

For the switching model, full-rank hidden Markov identifiability with distinct
emissions is prior work: Alexandrovich, Holzmann, and Leister,
*Nonparametric identification and maximum likelihood estimation for hidden
Markov models* (2016), [DOI](https://doi.org/10.1093/biomet/asw001).
A self-contained proof for the symmetric chain and its application to separate
recombination probabilities must not be advertised as the first general HMM
identifiability theorem.

The CFN star-polytope vertex description is due to Matsen, Mossel, and Steel,
*Mixed-up Trees: the Structure of Phylogenetic Mixtures* (2008),
[DOI](https://doi.org/10.1007/s11538-007-9293-y).
The manuscript distinguishes this starting description from the derived
projection inequalities and marginal obstructions.

## Final package and review records

All three catalogue entries are marked **partial**. The completed packages are:

| Package | Strongest result | Independent Palomar targets |
| --- | --- | ---: |
| [Rate moment certificates](../../drafts/evans2004.2-rate-moment-certificates/) | Sharp possible-length intervals from one contrast, positive-rate endpoint classification, exact rational endpoint enclosures and optimal local conditioning | 13 |
| [Star moment polytope](../../drafts/matsen2008.2-star-moment-polytope/) | Exact all-order pair/fourth projection with constructive separation; for every `n >= 6`, a positive law lies outside the star polytope while every proper marginal belongs | 16 |
| [Independent switching](../../drafts/francis2018-identifiability.3-independent-switching/) | Full symmetric HMM identification within the nonsingular separated class, unknown state count, exact switching-rank boundary and half-rate averaging/fibres | 12 |

The star result includes both directions between the actual endpoint-star
projection and the cardinality-mixture model. Its infinite obstruction includes
normalization, positivity, every Fourier coordinate and actual probability
marginalization. The switching result identifies the whole transition matrix up
to hidden-state permutation; that is not an assignment of rates to named
reticulations. Both competing HMMs must satisfy separation and nonsingularity.

The coordinating agent reviewed all three mathematical arguments. Separate
agents cross-reviewed the star and HMM arguments. Exact arithmetic checks and
high-precision regressions are recorded separately in each package; the rate
solver's rational enclosures are not a Lean refinement. Each paper was rendered
and visually checked. All 41 written Challenge/Solution signatures, canonical
definition independence, proof-source placeholder scans and v0.4 metadata schema
checks passed. The pinned Lean builds and runtime audits passed for all three
packages, with 155 RateMoment, 229 StarMoments and 218 IndependentSwitching
declarations audited for standard Lean axioms. The Palomar Comparator accepted
all 41 targets using both the Lean and NanoDa kernels.

Each directory contains `submission.zip` and `submission.sha256`. The archives
include the paper, pinned Lean project, independent statements and solutions,
metadata, checks, license, a static-check report and a per-file SHA-256 manifest.
They are reproduced with `tools/scripts/package_identifiability_drafts.py`; source
consistency is checked with `tools/scripts/check_identifiability_drafts.py`.

The per-question READMEs, theorem correspondence tables, and
`checks/VERIFICATION.md` files are the authoritative records of scope and
validation. No external submission, acceptance, or independent human review
is implied by the presence of Palomar metadata.
