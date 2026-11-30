# Selection and dependency audit

- Catalogue: 6598 rows; 826 explicitly open theoretical questions with no linked draft at main 1c274921c61b55d0fc9e338b1316b51c467b7685. The selected row is lafond2016.1 (2016, Section 6).
- Cavalli-Sforza 1967.12 was excluded after concurrent PRs #484, #489, #492, #506 and #507 appeared. No duplicate proof PR.
- Gascuel 2010.1 excluded: Li (2011) already proves the Yule monotonicity conjecture, as recorded in PRs #145 and #473.
- Exact-ID search of all-state PRs and branches found no previous PR for lafond2016.1 before creating this branch; broader SuperGeneTree search found lafond2016.2, PR #238, whose stronger claim entails the question. This package is explicitly a dependent exact-decision corollary, not an independent hardness discovery.
- Literature checked: 2015 BMC SuperGeneTree paper (Theorem 1 and conclusion), 2016 arXiv:1610.05068 / 2018 TCBB paper, and 2020 segmental Super-Reconciliation paper. The latter is a different objective. No claim of comprehensive historical priority.
- Source-reviewed the imported Main.lean theorem signatures, ProperColoring and Colorable definitions, and exact three new proofs. No compilation or external validation. Inherited library correctness is necessary for the result and not re-proved here.
- Changes confined to this question directory. The previous library's 13 files are copied byte-for-byte by existing Git blob identifiers for a self-contained Palomar project, with explicit attribution. No existing draft is modified.
