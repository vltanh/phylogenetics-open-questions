# Lean draft

The project pins Lean v4.37.0-rc1 and Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
The Challenge and Solution files have matching statements with eight unfinished Solution proofs.
Lean and Comparator compilation are deferred.

The definitions use labelled tree-edge bipartitions for the path metric and
witness test. The binary scaffold supplies its vertex map, least common ancestor,
speciation tags, anchors and displayed pairing. The four score targets state
the manuscript's supported-class, binary-score, star and contraction claims.
The geometry of actual trees justifies the input invariants about compatible
bipartitions, witness existence on a binary tree and refinement. The first
target uses Zhang et al.'s original Proposition 1 as its explicit hypothesis.
The fourth uses an edge representation in which retained induced splits have
kept their identifiers. Degree-two suppression can delete redundant copies of
the same split. The final target states the integer four-point witness test.
The manuscript gives the graph preprocessing and anchor computation, and the
Python reference implements them.

The added definitions encode child-side frontier signatures, balanced and
unbalanced class counts, and the implicit tripartition weight. The three
additional targets give the signature criterion and equality of implicit and
explicit local counts. The graph-to-frontier and dynamic-programming proofs
are in the manuscript.
