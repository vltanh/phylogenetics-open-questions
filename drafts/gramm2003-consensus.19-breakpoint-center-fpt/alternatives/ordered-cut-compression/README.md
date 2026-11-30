# Signed Breakpoint Center is fixed-parameter tractable

**Status: Claimed (complete mathematical proof for question gramm2003-consensus.19; Lean draft uncompiled).**

[Catalogue question](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv) · [Original dissertation, §7.5 question 3](https://d-nb.info/973911271/34) · [Manuscript](docs/paper.tex)

The radius-k decision and witness problem for signed permutations of a common gene set, with unrestricted input count, is solvable in deterministic 2^{O(k log(k+2))} poly(n,m) time. The proof uses two tagged edit sets, a bounded search on missing support, and an exact completion algorithm based on the relative order of cut ports. It does not assume that every optimal adjacency appears in an input.

## Files and reproducibility

- `docs/paper.tex`: complete mathematical proof, including equivalence to Gramm's signed successor model, connectivity, and runtime. Run pdflatex twice to make the PDF (not built here).
- `checks/verify.js`: dependency-free Node.js reference implementation and direct brute-force comparison. Run `node checks/verify.js`. The same functions were executed in the authoring session: 2120 comparisons passed.
- `lean/BreakpointCenter/Defs.lean`: shared finite-set and ordered gap model.
- `lean/palomar/BreakpointCenter/{Challenge,Solution}.lean`: matched theorem statements, with draft proofs in Solution, challenge placeholders only.
- `lean/palomar/BreakpointCenter/{comparator.json,formalization.yaml}`: Palomar metadata. Run `cd lean && lake update && lake build Palomar`, then use comparator configuration after build.
- `lean/scripts/Audit.lean`: axiom inspection (run after building Solution).

## Scope and verification boundary

The original radius question is answered mathematically; the separate three-input NP-hardness conjecture (gramm2003-consensus.20) is not claimed. The Lean draft formalizes the proof's distance identity, monotone branching, abstract finite search, and ordered placement compression; the equivalence of concrete genome paths to port signatures, separate-budget pruning, and the complexity analysis remain manuscript arguments. No Lean compilation, axiom audit, comparator replay, PDF build, or independent human review was performed. The Palomar files are a preparation package, not a verified submission. The catalogue TSV is deliberately unchanged in this single-directory PR.

## Selection and novelty audit

The catalogue row had no linked draft or known resolution; exact-ID and title PR searches (all states) returned no matches. The directory listing had no package for this question. The dissertation's signed successor definitions and question were checked directly. Searches for Breakpoint Center, signed permutations, radius and parameterized complexity identified the related 2021 Bulteau et al. unsigned directed multi-cut result, not a solution of this signed many-input formulation. Cunha, Sau and Souza (2024), https://doi.org/10.1186/s13015-024-00269-z, leave the related unsigned radius-FPT problem open. Concurrent work appeared during the initial push, so this independent signed proof is preserved under the existing PR rather than opening a third PR. Priority: long-standing precise question, unrestricted input count, constructive algorithm; no claim that literature search proves novelty.
