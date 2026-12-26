# allman2013.5 selection

Selected topic: **Finite-sample efficiency of generalized STAR** (2013).

# Selection and research ledger

Selection date: 29 November 2026. Catalogue snapshot: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The selection snapshot's **Other summary methods** family contained 74 theoretical rows: 62 marked open, six partial, four solved, and two claimed. These labels are a starting point, not a current-literature guarantee. Open PRs through #52 were screened before assigning work.

## Priority order

| Priority | Question | Why selected | Remaining scope |
| --- | --- | --- | --- |
| 1 | `degnan2009.5` | A long-standing robustness question with a tractable finite-state model and an exact identifiability boundary. | Asymmetric migration, unequal deme sizes, and unrestricted ancestral structure. |
| 2 | `allman2013.5` | A concrete algorithmic improvement can be proved from exact finite-sample topology probabilities. | More than two loci, larger trees, other tree-building and tie-breaking rules. |
| 3 | `allman2018-star.1` | Explicit inverse formulas can recover numerical branch parameters from an existing computationally cheap summary. | A single full distance summary on arbitrary numbers of taxa and general estimation error. |

Each question has its own directory and PR. The current review classifies this exact two-locus quartet result as Claimed: the original discussion permits specific species trees and small samples. Larger taxon sets and locus counts remain extensions. The other original tracks have their own scope records.

## Routes excluded or parked

- **Rooted-triple branch fitting (`degnan2009.2`, 2009):** MP-EST already estimates topology and internal coalescent-unit branch lengths using a rooted-triple pseudo-likelihood. Its Methods section explicitly credits Degnan et al.'s suggestion. Reimplementing that idea would not constitute a new solution. Source: [Liu, Yu and Edwards (2010)](https://doi.org/10.1186/1471-2148-10-302).
- **Existence of R* inconsistency under structure:** already established by [DeGiorgio and Rosenberg (2016)](https://pmc.ncbi.nlm.nih.gov/articles/PMC4947426/), building on [Slatkin and Pollack (2008)](https://doi.org/10.1093/molbev/msn172). The new track concerns exact quantitative boundaries and changes over successive regimes, and credits those earlier results.
- **STAR moment-based optimization:** [Degnan (2013)](https://psb.stanford.edu/psb-online/proceedings/psb13/degnan.pdf) already studies means, variances and normal approximations. The selected track uses exact probabilities of the entire output topology and specifies its finite-sample limits.
- **Complete-taxon MDC hardness (`zhang2011.1`, 2011):** the existing ILS research already records incomplete attempts. No complete reduction was found in this selection pass, so it was not chosen for another speculative solution package. See [PR #25](https://github.com/vltanh/phylogenetics-open-questions/pull/25) and [PR #47](https://github.com/vltanh/phylogenetics-open-questions/pull/47).
- **Existing summary-method packages:** normalized MDC and the caterpillar clade ideal (#13), representative-sampling STAR (#34 and #36), clade uncertainty and iMAC (#36), GLASS design and clade branch recovery (#47), and the clade-summary boundary of STAR (#48) were excluded from duplicate claims.

## Executed verification

All 20 original targets pass the pinned build, target axiom audits, NanoDa and Lean. The enforcing whole-library audit checks 440 declarations using standard axioms only. All 68 original library signatures and shared definitions are preserved. Independent exact calculations, literal-source checks and official metadata validation also pass. Exact source hashes and proof-repair details are in VERIFICATION.md and checks/kernel-verification.json. External submission and acceptance are not claimed; historical priority remains subject to specialist review.
