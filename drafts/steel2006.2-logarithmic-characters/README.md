# A literature resolution of the logarithmic binary-character conjecture

**Status: Claimed (literature resolution; formalization draft, not kernel verified).** Catalogue row `steel2006.2`, Steel and Penny (2006), §9.4, p.168.

Chai–Housworth (2011) settled Conjecture 9.4.3 by a constructive logarithmic upper bound for binary characters. The accompanying note gives the necessary condition n−c(T) ≤ r^k, where c(T) is the number of cherries; in particular the logarithmic order is optimal.

## Literature and duplicate audit

- Original: https://doi.org/10.1093/acprof:oso/9780199297306.003.0009
- Chai–Housworth (2011): https://doi.org/10.1007/s11538-010-9579-3 ; indexed abstract https://pubmed.ncbi.nlm.nih.gov/20827512/ explicitly records the solution. Full text unavailable in this session.
- Checked catalogue row, draft-directory names and open/closed PR search for the exact ID; no directly matching draft/PR located. No novelty claim for the elementary finite inequalities.

## Package and exact scope

- `docs/paper.tex`: draft manuscript with proofs, published dependencies and limitations.
- `lean/palomar/LogCharacters/Challenge.lean` and `Solution.lean`: matching abstract statements; solution contains no explicit sorry or axiom declarations. Concrete phylogenetic hypotheses are justified in prose; their graph-level formalization and cited upper constructions are not included. This is a manually reviewed draft, NOT a kernel-verified proof of the entire paper.
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lean-toolchain`: Palomar-style packaging based on fischer2025-perfect.3. Schema/comparator execution and Lean compilation have not been performed. Do not submit as fully verified before these checks and the missing concrete formalizations.
- Run `python checks/verify.py` from this directory for a textual statement comparison; run `cd lean && lake update && lake build` for compiler verification. No PDF built.

| Lean declaration | Paper |
|---|---|
| row_bound | Lemma 1, abstract row bound |
| cherry_row_bound | Theorem 1, finite cherry inequality under explicit representative hypotheses |

The original catalogue question is closed in the literature. The PR is a literature-resolution record and companion draft, not a claimed new solution.
