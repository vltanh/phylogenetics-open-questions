# Breakpoint Center is fixed-parameter tractable in the radius

**Question:** gramm2003-consensus.19. **Status: Claimed (mathematical proof; formal draft not compiled).**

Gramm (2003, thesis, §7.5, p. 135) asks whether Breakpoint Center is fixed-parameter tractable with respect to the maximum distance. This package gives an exact algorithm with time $d^{O(d)}\operatorname{poly}(n,k)$, for arbitrary numbers of signed orderings, and for unsigned linear permutations under either directed or undirected adjacency conventions. The latter is the Breakpoint Closest question left open in Cunha, Sau and Souza (2024).

The central insight is to branch on **both** insertion of a nonreference adjacency and deletion of a reference adjacency. A temporarily cut cycle is not charged to the search budget; a violated input identifies either a new input adjacency of the witness or a different edge of a relevant cycle that the witness must delete.

- [Draft paper](docs/paper.md): full theorem, algorithm, proof, complexity, and related work.
- [Lean core](lean/BreakpointCenter/Core.lean): finite-set triangle inequality, branch-count lemma, degree-conflict lemma, cycle-branch lemma and exact fuel-bounded search soundness/completeness.
- [Palomar Challenge](lean/palomar/BreakpointCenter/Challenge.lean), [Solution](lean/palomar/BreakpointCenter/Solution.lean), [Comparator configuration](lean/palomar/BreakpointCenter/comparator.json), [metadata](lean/palomar/BreakpointCenter/formalization.yaml).
- [Signed implementation/check](checks/check_signed.py), [unsigned implementation/check](checks/check_unsigned.py).

## Reproduction

From this directory:
~~~sh
python3 checks/check_signed.py
python3 checks/check_unsigned.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
# With Comparator installed:
lake env lake comparator --config=palomar/BreakpointCenter/comparator.json
~~~

The Python checks were executed: 7,353 signed decisions and 2,601 unsigned decisions matched the optimum found by brute-force enumeration. These are exhaustive for the specified small reference-fixed triples and deterministic samples for larger orders, not the proof of the theorem. No Lean installation was available during this pass. The Solution and Core contain draft proofs without placeholders; Challenge has the intentional holes. The graph-to-certificate construction, genome encoding/decoding and actual runtime analysis are proved in the paper, not formalized in Lean. The Lean statements are the exact finite-set and search lemmas used in the paper. No assertion of kernel verification or completed Comparator submission is made.

## Prior work and scope

[Gramm (2003)](https://d-nb.info/973911271/34), §7.5, p. 135, is the source of the catalogue question. [Gramm and Niedermeier (2002)](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128) solve the sum-of-distances parameterization, not this radius parameterization. [Cunha, Sau and Souza (2024)](https://doi.org/10.1186/s13015-024-00269-z) explicitly leave Breakpoint Closest FPT in radius open; their polynomial-kernel lower bound for the unsigned case is compatible with our exponential-in-radius search. Searches for the question identifier, Breakpoint Center and Breakpoint Closest in open and closed repository PRs returned no matches; the catalogue row had no package or recorded resolution when selected. Literature searches for later FPT results found none; priority remains subject to independent review.

The separate three-input NP-hardness conjecture (gramm2003-consensus.20) and other rearrangement metrics are not claimed here.

## Independent ordered-cut proof

[Alternative proof and package](alternatives/ordered-cut-compression/README.md) uses a distance identity, monotone tagged-edit constraints, and a terminal cut-position compression lemma. This gives the same FPT order of growth for the original signed problem by a different route. The executable JavaScript comparison passed 2,120 decisions against a brute-force oracle. Its separate Lean draft and Palomar files are uncompiled and cover the finite-set and ordered-placement lemmas, not the genome-path encoding or complexity. The main cycle-aware proof is broader and uses polynomial work per node. This alternative is kept within the same question directory rather than opening a further duplicate PR.
