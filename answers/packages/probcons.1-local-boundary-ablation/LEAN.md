# Draft Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean and Comparator compilation were deferred. All seven Solution proofs remain unfinished. The definitions introduce no project axioms or placeholders.

The draft defines weighted finite paths on the consumed-length grid, their three move types, start and stop masks, the prefix and suffix sums, and the mass of histories containing a marked match. It takes the core emissions relative to the same background used by insertion states and flanks, as in the paper. A path has at most the sum of both word lengths because each move consumes at least one letter.

The statements cover the recurrences, terminal sum, marked match and posterior factorization, and the exact support and common weights with fixed or free endpoints. Background cancellation, complexity, the example directions of change, floating-point implementation, and the empirical comparison remain manuscript-level. The standalone archive includes the paper, pinned Lean source, and benchmark source, scores and checks.
