# Reticulation costs for LCA comparisons

The library uses Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run the following from this directory.

```sh
python3 -B scripts/sync.py --check
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](palomar/OrdinalLCA/Challenge.lean) imports the definitions. [Solution](palomar/OrdinalLCA/Solution.lean) gives the proofs. The [Comparator configuration](palomar/OrdinalLCA/comparator.json) and [alignment](palomar/OrdinalLCA/formalization.yaml) follow the same target order. The kernel audit calls `collectAxioms` on declarations in the library and Solution and requires all named targets.

[ProblemDefs](OrdinalLCA/ProblemDefs.lean) describes arbitrary comparisons on a finite support with ordered endpoints representing the underlying unordered pairs. A network has a root reaching every vertex. The phylogenetic condition excludes outdegree one at indegree below two. [Finite](OrdinalLCA/Finite.lean) proves that the excess budget test reduces to a bounded family of such networks.

[Defs](OrdinalLCA/Defs.lean) and [BoundDefs](OrdinalLCA/BoundDefs.lean) give the binary and ordinal hypotheses. [Main](OrdinalLCA/Main.lean) proves the exact extra-leaf threshold for binary normal networks together with optimal reticulation count. The level analysis and the general degree-cap construction are in the manuscript.

[Upper](OrdinalLCA/Upper.lean) compresses paths between the selected vertices using blocks. [BlockLca](OrdinalLCA/BlockLca.lean) proves that duplicate vertices preserve every old LCA and cannot become unique LCAs. [Entropy](OrdinalLCA/Entropy.lean) and [Extremal](OrdinalLCA/Extremal.lean) prove the matching lower bound via incompatible Boolean tables. The size measure counts taxa and supported pairs. A square of order `r` has `2r` supported pairs and `r²` comparison rows for positive `r`.
