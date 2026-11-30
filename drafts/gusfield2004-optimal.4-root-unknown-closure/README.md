# Root-unknown galled-tree reconstruction — literature closure

**Catalogue ID:** `gusfield2004-optimal.4`  
**Status: Claimed (previously resolved in literature; no novelty claim).**  
**Formal status:** uncompiled, manually reviewed draft of the finite optimization reduction only.

The original question asks for a polynomial root-unknown algorithm that finds an optimal galled-tree when one exists. Gusfield (2005), [DOI](https://doi.org/10.1016/j.jcss.2004.12.009), explicitly solves it in O(nm+n³), including optimality against arbitrary infinite-sites networks permitting multiple crossovers. The [technical report](https://csiflabs.cs.ucdavis.edu/~gusfield/unrootedform.pdf) contains Theorems 2.2, 2.4 and 3.6. The optimum is the number of nontrivial components of the incompatibility graph, conditional on a galled-tree existing.

The note in [docs/paper.tex](docs/paper.tex) gives a simpler finite observed-root scan, not an asymptotic improvement. The three formal theorem statements are in [lean/palomar/RootUnknown/Challenge.lean](lean/palomar/RootUnknown/Challenge.lean) and proofs in [lean/RootUnknown/Main.lean](lean/RootUnknown/Main.lean). The published rooted solver and structural results are explicitly quantified hypotheses. The Lean draft does not formalize graph/network semantics or the cited algorithms themselves; do not present this as a new formal resolution of those dependencies.

Repository check: the catalogue row was open with empty known/drafts/works fields. Exact-ID and root-unknown topic PR searches returned no matches across open/closed PRs on 2026-11-30. The original `random-notes` repository redirects to this repository; the reference layout is `drafts/fischer2025-perfect.3-fixing-taxon-extremum`.

Build source: `cd lean && lake update && lake build`. Lean has not been run; Challenge intentionally has holes; Solution and Main contain no intentional holes. See [checks/AUDIT.md](checks/AUDIT.md). Not submitted to Palomar; challenge/solution source layout is provided for later checking.
