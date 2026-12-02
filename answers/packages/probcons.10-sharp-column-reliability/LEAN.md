# Draft Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean and Comparator compilation were deferred. All nine Solution proofs remain unfinished. Definitions contain no placeholders or project axioms.

- Partitions are represented by maps to canonical minimum labels. Alignments assign to each residue a column index in the order of its row. Unused indices are allowed because deleting them leaves the projection unchanged.
- The finite-law statements cover projection and lift, coherence, the sharp range with sparse endpoints, and the expected pair count. The cut targets give the separation identity and sharp lower endpoint for coherent inputs.
- The count recurrence allows a nonnegative remainder through an additive equality. The threshold statements give the exact range from the attainable counts immediately below and above the threshold split, and the specialized all-correct range. Entries for trivial thresholds and the singleton case, complexity analysis, and the illustrative counterexamples are proved in the manuscript.

The archive includes the paper, pinned project, Challenge, Solution, Comparator metadata and exact rational checks. Challenge and Solution expose the same draft theorem interfaces.
