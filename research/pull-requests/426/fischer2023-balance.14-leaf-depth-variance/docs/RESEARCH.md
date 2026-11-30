# Research and priority record

Question: `fischer2023-balance.14`, **Tree shape and balance**, theoretical.

The TSV asks: “Determine the variance of the variance of leaf depths under the Yule model and under the uniform model.” The source is Chapter 7, p. 74, of Fischer et al., *Tree Balance Indices: A Comprehensive Survey* (2023), DOI [10.1007/978-3-031-39800-1](https://doi.org/10.1007/978-3-031-39800-1).

## Selection and overlap screen

The initial candidate was adjacent question `.13`, asking for an explicit minimum, a characterization and a count of minimizers for leaf-depth variance. The original paper already supplies an exact O(n log n) minimization algorithm. A generic dynamic program would repeat a known result and would not answer the remaining characterization/counting question. That candidate was parked; this contribution makes no new claim about its minimizers.

Repository screening covered main-tree file names/content, seven relevant historical branch tips, and all-state GitHub pull-request searches for the exact question IDs and leaf-depth/variance phrases. The inspected main revision was `0960bcc7ac47dc7e28b8be676aaefecac5665507`; the catalogue blob was `07a767ade1c4ef0f7ec40269fc426064d3d2d1f1`. No earlier `.14` approach was found, including a final all-state exact-ID search before publication. Existing results about Sackin variance, Colless variance, maximum width and unrelated balance questions were excluded as duplicates or assigned to other agents. [repository-audit.json](repository-audit.json) records the branch tips, excluded work, broad PR queries and repository provenance.

Primary literature searches used combinations of “variance of leaf depths”, “variance of the variance”, “Yule”, “uniform”, “PDA”, “Coronado”, and the exact question title, including later work citing the 2020 paper. Search date: 2026-11-29. Negative search results establish the scope of the search, not proof that an unindexed result does not exist.

## What was already known

1. Tomás M. Coronado, Arnau Mir, Francesc Rosselló and Lucía Rotger, *On Sackin’s original proposal: the variance of the leaves’ depths as a phylogenetic balance index*, BMC Bioinformatics 21, 154 (2020), DOI [10.1186/s12859-020-3405-1](https://doi.org/10.1186/s12859-020-3405-1), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7181513/). This supplies both model means of V and the minimization algorithm. Its variance results concern Sackin and total cophenetic indices; they do not evaluate Var(V). We reproduce the two known means as checks and attribute them explicitly.

2. Fischer et al. (2023), cited above, explicitly lists Var(V) under both laws as open. The maintained [variance-of-leaf-depths fact sheet](https://treebalance.wordpress.com/variance-of-leaf-depths/) was also checked.

3. Daniel J. Bauman and Noah A. Rosenberg, *Basis statistics for phylogenetic tree shape: tree balance formulas beyond expectations*, arXiv:[2610.40894](https://arxiv.org/abs/2610.40894) (2026), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13735027/). This new preprint gives many Yule covariances but explicitly excludes leaf-depth variance from both proposed bases (Table 1 and §4.3). Section 7.2.5 proposes a leaf-depth basis as future work. Thus its broad variance results do not already answer `.14`.

## Result and intended scope

**Status: Claimed.** The paper gives explicit, nonrecursive formulas for Var(V) for every positive number of leaves under both Yule and PDA/uniform laws. There are no unresolved leaf counts or parity classes. The accompanying calculation also gives every PDA joint moment S^a Q^b with a+2b≤4, a finite coefficient table that may be reused for related depth statistics.

The main contribution is the pair of variance formulas, not the previously known means or the standard equivalence between uniform labelled trees and the pushforward of uniform ordered trees. No general claim about all branching models is made.

## Verification record

- Symbolic Yule certificate identities were derived as polynomial identities in the first five power sums of the depth multiset.
- PDA coefficients were derived independently twice, using root grafting and Laurent-polynomial generating functions.
- `checks/verify.py` enumerates all 19,767 unordered rooted binary shapes with 1–16 leaves. It constructs Yule probabilities recursively and PDA probabilities from shape symmetries, independently of the moment recurrences. All 32 exact rational variance comparisons and all probability normalizations pass.
- The Lean source contains actual leaf-splitting histories and actual ordered-tree sums. Their moment recurrences are proved from these objects; the final moment equations are not hypotheses.
- The Lean files were inspected against the pinned Mathlib source and independently reviewed by other agents. **Lean was not compiled or kernel-checked.** The draft contains no proof admissions or added axioms; this is not a claim of completed machine verification.
- The package is prepared for Palomar review. It has not been submitted to or accepted by Palomar.
