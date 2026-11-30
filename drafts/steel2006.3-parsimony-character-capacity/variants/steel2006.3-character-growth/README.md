# Logarithmic parsimony versus linear convex character requirements

**Status: Claimed (literature resolution; formalization draft, not kernel verified).** Catalogue row `steel2006.3`, Steel and Penny (2006), §9.4, p.168.

For each fixed r≥2, the minimum number of r-state characters uniquely selecting a binary tree by unordered parsimony is Θ(log n), while the minimum number jointly defining it without homoplasy is Θ(n), uniformly in tree shape. The latter equals ceil((n−3)/(r−1)) for sufficiently large n (Bordewich–Semple 2015), and exactly n−3 for binary characters.

## Literature and duplicate audit

- Original: https://doi.org/10.1093/acprof:oso/9780199297306.003.0009
- Chai–Housworth (2011): https://doi.org/10.1007/s11538-010-9579-3 ; indexed abstract https://pubmed.ncbi.nlm.nih.gov/20827512/ explicitly records the solution. Full text unavailable in this session.
- Semple–Steel (2002), lower bound credited in Bordewich–Semple (2015); sharp large-n result: https://doi.org/10.1137/130924469 .
- Checked catalogue row, draft-directory names and open/closed PR search for the exact ID; no directly matching draft/PR located. No novelty claim for the elementary finite inequalities.

## Package and exact scope

- `docs/paper.tex`: draft manuscript with proofs, published dependencies and limitations.
- `lean/palomar/CharacterGrowth/Challenge.lean` and `Solution.lean`: matching abstract statements; solution contains no explicit sorry or axiom declarations. Concrete phylogenetic hypotheses are justified in prose; their graph-level formalization and cited upper constructions are not included. This is a manually reviewed draft, NOT a kernel-verified proof of the entire paper.
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lean-toolchain`: Palomar-style packaging based on fischer2025-perfect.3. Schema/comparator execution and Lean compilation have not been performed. Do not submit as fully verified before these checks and the missing concrete formalizations.
- Run `python checks/verify.py` from this directory for a textual statement comparison; run `cd lean && lake update && lake build` for compiler verification. No PDF built.

| Lean declaration | Paper |
|---|---|
| row_bound | Lemma 1, abstract row bound |
| cherry_row_bound | Theorem 1, finite cherry inequality under explicit representative hypotheses |
| convex_budget | Lemma 2, abstract coverage budget |
| uniform_convex_budget | Theorem 2, uniform finite edge inequality under explicit coverage hypotheses |
| split_defines | Lemma 3, split containment |

The original catalogue question is closed in the literature. The PR is a literature-resolution record and companion draft, not a claimed new solution.
