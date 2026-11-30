# supertriplets.1 — Anchored triplet asymmetric median supertrees

**Mathematical status: Claimed.** Original conjecture (Ranwez, Criscuolo and Douzery 2010, §2.1): TAMS is NP-hard. We prove NP-completeness even with three-taxon source trees sharing an anchor, allowing nonbinary candidate trees; the weighted anchored optimum is exactly twice the minimum feedback arc weight. The reduction also preserves approximation ratios and deterministically rounds to a caterpillar.

- [Paper (LaTeX)](docs/paper.tex)
- [Definitions](lean/AnchorTAMS/Defs.lean), [proofs](lean/AnchorTAMS/Main.lean)
- [Palomar challenge](lean/palomar/AnchorTAMS/Challenge.lean), [solution](lean/palomar/AnchorTAMS/Solution.lean), [metadata](lean/palomar/AnchorTAMS/formalization.yaml)
- [Literature and repository audit](PRIOR_WORK.md)
- [Independent finite checks](checks/verify.py)

Reproduce: `python3 checks/verify.py`; for future formal verification: `cd lean && lake update && lake build`. The Lean draft was manually reviewed but not compiled. The exact weighted rank rounding and threshold theorem match the manuscript; the tree correspondence and complexity corollary are manuscript proofs only. Palomar source layout follows the reference package; preflight and Comparator replay are pending. No kernel-verification or submission receipt is claimed. The draft is intended for review, not a published result.
