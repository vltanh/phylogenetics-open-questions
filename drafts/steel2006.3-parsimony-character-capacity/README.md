# Character capacity and robustness of parsimony identification

**Question:** `steel2006.3`. **Status: Claimed (complete growth-rate answer, literature resolution; finite refinement).** This does not claim priority for the growth-rate solution or assert novelty of the refinement. Lean is a manually reviewed draft, not kernel verified. Palomar is a prepared source package, not a successful submission.

For fixed q≥2, every unrooted binary phylogenetic tree T with n leaves requires Θ(log n) characters for unique maximum-parsimony identification and Θ(n) for unique homoplasy-free identification. Chai and Housworth (2011) solved the adjacent logarithmic upper-bound conjecture steel2006.2; Semple and Steel (2002) and Bordewich and Semple (2015) established the homoplasy-free bounds. The latter exact eventual bound is ceil((n−3)/(q−1)).

The finite refinement uses n−c(T) representatives of disjoint cherries and other leaves. A swap of two representatives changes the topology; its score changes by at most twice their Hamming distance. If the gap is g, deleting t columns with 2t<g must leave distinct representative rows. Thus n−c(T)≤q^(m−t). This also bounds identification robust to deletion of t columns, and gives an inexpensive certificate of non-uniqueness when non-cherry profiles coincide.

- [Manuscript source](docs/paper.tex)
- [Literature and duplicate audit](LITERATURE.md)
- [Lean solution](lean/palomar/ParsimonyCapacity/Solution.lean)
- [Palomar challenge](lean/palomar/ParsimonyCapacity/Challenge.lean)
- [Comparator configuration](lean/palomar/ParsimonyCapacity/comparator.json)
- [Metadata](lean/palomar/ParsimonyCapacity/formalization.yaml)
- [Independent checks](checks/verify.py)

The solution and challenge have the same four finite theorem signatures; the solution has no proof placeholders. These statements take the swap-score hypotheses explicitly. The graph reduction, published construction and published convex-character bound are manuscript-only, so this is not an end-to-end formalization of the original question. The paper clearly identifies this boundary. The reference toolchain is v4.37.0-rc1, matching the Fischer–Pott package. Lean is not installed in the drafting environment.

## Reproduce

    python3 checks/verify.py
    cd docs && pdflatex paper.tex && pdflatex paper.tex && cd ..
    cd lean
    lake update
    lake exe cache get
    lake build
    lake env lean scripts/Audit.lean
    lake env lake comparator --config=palomar/ParsimonyCapacity/comparator.json

Python checks were run independently on 3, 15 and 105 trees with 4, 5 and 6 leaves (105,888 binary-character swap checks; all passed). They are regression tests, not the proof. TeX, Lean, and Comparator commands are provided for reproduction; no successful build is asserted. Submit only after the draft is checked and Palomar metadata validated. This PR deliberately leaves the shared TSV files unchanged to avoid concurrent edits.
