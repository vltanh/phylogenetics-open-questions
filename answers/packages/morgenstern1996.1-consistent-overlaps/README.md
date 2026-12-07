# Consistent multidimensional overlap weights for DIALIGN diagonals

[`morgenstern1996.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/morgenstern1996.1.json) asks for a multiple-alignment method that uses consistent multidimensional overlaps. The draft keeps the original induced diagonal scores and maximizes the sum of clipped overlaps that can coexist with a focal diagonal. [Original paper, Eqs. (12)–(14) and Conclusions](https://doi.org/10.1073/pnas.93.22.12098)

With the focal diagonal fixed, each third sequence can be optimized independently. A chain of weighted blocks computes the exact feasible overlap bonus in \(O(m^2\log(m+1))\) arithmetic operations for \(m\) witnesses, independent of the fragment lengths. For one pairwise alignment per pair, each third-sequence subproblem is also an exact bipartite cut. In that setting the raw overlap sum can be twice the realizable score, and a one-column example attains the factor. The multiple-alignment procedure sorts by the exact bonus and adds the focal diagonal and its supporting residues together whenever the current constraints can accommodate the bundle. The library-wide assembly is greedy.

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Executable interval scorer, alignment procedure, and checker](checks/verify.py) with [recorded output](checks/results.json). Run `python checks/verify.py` from this directory. The checker compares local optima and subset feasibility against exhaustive enumeration, tests long compressed intervals, and verifies the selected bundles against their output columns.
- [Lean definitions](lean/ConsistentOverlap/Defs.lean) and [proofs](lean/ConsistentOverlap/Main.lean) cover simultaneous embedding, independent row optimization, chain realization, conflict cuts, the sharp retention bound and the acyclic quotient criterion. The manuscript and exact checker cover interval compression, the accelerated chain search and greedy bundle assembly.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). This project pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the research. The manuscript credits the original diagonal weighting, segment alignment and cut-based consistency methods.
