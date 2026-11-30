# Source and duplication audit

Date: 2026-11-30. Base: 1c274921c61b55d0fc9e338b1316b51c467b7685.

- Catalogue row: farach1995.1, gene-tree / distance-based inference, 1995, theoretical open problem, status open and no draft path at audit.
- Scanned the 6,599-row catalogue for pre-2016 theoretical open questions with no draft or works fields; 1,402 rows met the filter. Screened the latest 100 PR titles and searched all PR states for the exact question ID (no matches).
- Main-tree code search found earlier explicit parking in drafts/eickmeyer2008-geometry.3-agglomeration-counts/docs/SELECTION.md, drafts/chang2013.1-maximization-hardness/docs/SOURCE_AUDIT.md, and research notes. The former identified exactly the nonnegative-edge obstacle. No existing solution in those notes. Other source branches research/farach1995-1-increment-gap, research/farach1995.1-one-sided-gap and research/farach1995.1-one-sided-hardness-20261130 were all identical to main when compared. They may represent concurrent efforts; this separate branch neither overwrites them nor establishes novelty over unpublished work in progress.
- Checked the original question and definitions in the conference text of Farach–Kannan–Warnow (1993), sections 2 and 7, and the 1995 Algorithmica bibliographic record (doi:10.1007/BF01188585). The objective is coordinatewise domination plus maximum increment, not best fit.
- Checked the 1997 Warwick report RR330 for Agarwala et al., Section 5, Theorem 5.2 and Corollary 5.3, and the final 1999 DOI 10.1137/S0097539795296334. The source gap is 2 versus 9/4 for two-sided error. Its published hardness is credited. No assumption of triangle inequality for the source dissimilarity is needed; the doubled target is a metric.
- Also searched Chepoi–Fichet (2000) and Thorup's 2022 numerical taxonomy survey; these concern two-sided fitting, including constrained-root fits. No explicit earlier twin-trimming one-sided reduction was found in this targeted search. This is not a proof of publication priority.
- Considered BNNI consistency and the NJ full topology-region boundary; earlier repository notes park them, and neither is claimed here.

## Verification boundary

The exact equivalence and gap are mathematical results. The Lean code uses explicit realization/segment hypotheses corresponding to the classical representation theorem. The proof was reviewed against each paper step, without compilation, external Lean verification, or comparator replay. The NP membership proof and transfer from the published 3SAT gap are paper-level arguments. Claim status refers to complete mathematical resolution, not machine verification. The original problem is resolved conditional only on standard published results and the proved reduction.
