# Draft Lean and Palomar source

The project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean and Comparator compilation are deferred. The eight Solution theorem proofs are unfinished. Definitions contain no placeholders or project axioms.

- Theorem 1 uses the pair transition and emission factors of Eq. (2). The draft defines the ordered trace transposition and states compatibility, involutivity, edge balance and the outward center score factor. It takes the three branch probabilities as inputs.
- Theorem 2 uses the three-star transition expressions of Eq. (5). The draft gives the bound on repeating a center-only state and the optimum over all possible repeat counts at one prefix. The explicit letter maxima, prefix iteration, traceback, center length and operation counts remain manuscript proofs.
- Theorem 3 uses the positive exterior factor and a finite subset of the countable normalized joint law. The draft states strict gain and the bound on the number of distinct states above the initial weight. Normalization and applying this bound to an exhaustive sweep remain at manuscript level.

`lean/palomar/ThreeNeighbor/` contains the paired Challenge and Solution, Comparator settings and source metadata. The ZIP includes a standalone copy, with the manuscript and exact rational checks.
