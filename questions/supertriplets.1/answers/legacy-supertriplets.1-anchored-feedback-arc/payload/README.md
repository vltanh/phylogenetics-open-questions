# supertriplets.1 — Anchored triplet asymmetric median supertrees

**Status: Verified duplicate of the main hardness result.** Original conjecture (Ranwez, Criscuolo and Douzery 2010, §2.1): TAMS is NP-hard. We prove NP-completeness even with three-taxon source trees sharing an anchor, allowing nonbinary candidate trees; the weighted anchored optimum is exactly twice the minimum feedback arc weight. The reduction also preserves approximation ratios and deterministically rounds to a caterpillar. The [canonical package](variants/supertriplets.1-anchored-tams-hardness/) presents the same rank rounding with an arc multiset and the stronger tournament restriction. This package keeps an explicit weight per arc.

- [Paper (LaTeX)](docs/paper.tex)
- [Definitions](lean/AnchorTAMS/Defs.lean), [proofs](lean/AnchorTAMS/Main.lean)
- [Palomar challenge](lean/palomar/AnchorTAMS/Challenge.lean), [solution](lean/palomar/AnchorTAMS/Solution.lean), [metadata](lean/palomar/AnchorTAMS/formalization.yaml)
- [Literature and repository audit](PRIOR_WORK.md)
- [Independent finite checks](checks/verify.py)

Run `python3 checks/verify.py` for the 729 exact weighted digraph cases. The pinned Lean build, local axiom audit and default-kernel Comparator passed both targets. The manuscript proves the tree correspondence and complexity corollaries. NanoDa replay is pending.
