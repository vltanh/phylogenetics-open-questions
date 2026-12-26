# Literature and repository audit

Audit date: 2026-11-29. Question: `maple.3`, category **Incremental reconstruction**.
Original source: De Maio et al. (2023), discussion, p. 751,
[DOI](https://doi.org/10.1038/s41588-023-01368-0).

## Repository exclusion

The base was `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The repository working
tree, remote branch names, and all 286 open/closed PRs available in the audit were
searched for MAPLE, CMAPLE, insertion likelihoods, Poisson indels, sparse likelihoods,
and virtual trees. No previous `maple.3` attempt or overlapping sparse insertion
likelihood result was found. Other ongoing category research was excluded from
this directory. Only this directory is changed by its PR.

## Primary sources and disposition

| Source | Established result and effect on this attempt |
| --- | --- |
| [De Maio et al., MAPLE, 2023](https://doi.org/10.1038/s41588-023-01368-0) | Asks for efficient insertion representation and indel modeling. Existing reference padding is possible but described as inefficient/incomplete. This is the target, not a claim that indel models did not exist. |
| [Current MAPLE repository](https://github.com/NicolaDM/MAPLE) | The retrieved README still recommends reference alignment with inserted material removed. It documents substitution/rate/error models, not a complete insertion-aware extension. |
| [Bouchard-Côté and Jordan, PIP, 2013](https://doi.org/10.1073/pnas.1220450110) | Exact single-origin indel likelihood in `O(nm)`; Section 3 already localizes a column's insertion to ancestors of the MRCA of its nongap observations. Both model and origin-localization principle are prior work. |
| [Alekseyenko, Lee, Suchard, 2008](https://doi.org/10.1080/10635150802434394) | Multistate stochastic Dollo models already combine single origin, deletion, and state evolution. We do not claim this model construction. |
| [Jowkar et al., ARPIP, 2023](https://doi.org/10.1093/sysbio/syac050) | Likelihood-based ancestral reconstruction with insertions and deletions under PIP; distinct from repeated sparse-column query indexing on one fixed tree. |
| [Izquierdo-Carrasco, Smith, Stamatakis, 2011](https://doi.org/10.1186/1471-2105-12-470) | Established compression of all-gap/missing-data subtree calculations. Our observed biological absences have nontrivial, state-dependent likelihood vectors and must retain source intensities. |
| [Kobert, Stamatakis, Flouri, 2017](https://doi.org/10.1093/sysbio/syw075) | Established site/subtree repetition compression. Reusing conditional vectors is not claimed as new here. |

The searched literature supports an **application-level Partial result**: the
combined insertion-intensity-aware sparse query formulas, supporting arbitrary
finite substochastic edge kernels with a fixed shared index. The audit does not
establish bibliographic priority for generic support-sensitive tree inference,
matrix path products, or virtual-tree techniques.

Representative targeted searches included `"Poisson indel" "sparse"`,
`"Poisson indel" "lowest common ancestor"`, `"Poisson indel" "compression"`,
`"phylogenetic likelihood" "virtual tree"`, `"phylogenetic likelihood" "gappy"`,
and `"stochastic Dollo" "likelihood" "complexity"`. Primary publisher papers,
author repositories, and PubMed/PMC full texts were compared.

## Nearby catalogue questions already advanced in the literature

These are audit findings, not additional claimed results or separate new attempts.

- `maple.2`: the C++ implementation is supplied by
  [CMAPLE (2024)](https://doi.org/10.1093/molbev/msae134). Multiple-reference
  compression and further parallelization are supplied by
  [CMAPLE 2 (2026 preprint)](https://doi.org/10.64898/2026.06.15.732229).
  This substantially answers the listed implementation directions; it does not
  prove every possible efficiency improvement is complete.
- `cmaple.3` and `cmaple.4`: the underlying MAPLE rate-variation and recurrent-error
  model directions are addressed by
  [De Maio et al., Nature Methods 2026](https://doi.org/10.1038/s41592-025-02932-8).
  Theory/model availability must be distinguished from the status of a particular
  CMAPLE release or API port.
- `cmaple.6`: CMAPLE already offers dataset-level selection between CMAPLE and
  classical IQ-TREE. The proposed branchwise hybrid remains a different, broader
  goal. We did not start an overlapping generic pruning or error-bound project.

## Remaining mathematical and engineering gaps

The proved compiler contracts paths while preserving complete origin sums. The
indexed implementation uses the same factors but relies on ordinary ancestor and
LCA tables. Its source/transfer regrouping identities and support-size budget have
Lean drafts; the indexing algorithm itself does not. The exact rational verifier
compares it with two independently organized full-tree calculations.

A full solution of `maple.3` additionally requires indel homology/representation
choices, long-indel dependence, unknown-data semantics, integration with MAPLE's
approximate substitution likelihoods, dynamic model/topology updates, and useful
large-data performance. None is hidden in the theorem hypotheses as a supposed
solved subproblem.
