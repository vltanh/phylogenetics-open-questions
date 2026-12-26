# Exact finite uniform LCS distribution

[Fu and Lou, Section 4, Theorems 3 and 4](https://doi.org/10.1016/j.jspi.2007.03.063) condition on the shorter word and track whether any of its length-`l` subsequences has been found. The [Lean theorem](lean/LcsNullTail/Main.lean) proves the integer counting form for two independent uniformly sampled words of lengths `n` and `N` on a common alphabet of size `q`. Dividing the count by `q^(n + N)` gives the strict cumulative probability.

The state stores the unconsumed suffix of every pattern. A matching letter advances its head, and an empty suffix records a completed match. The proof counts longer words that finish without completing any pattern and sums these counts over the shorter words.

Run `lake build` and `lake env lean scripts/Audit.lean` from [the Lean project](lean/). The [comparison configuration](lean/palomar/LcsNullTail/comparator.json) targets the finite count identity. The radius-two transfer and mean ball asymptotic belong to the separate manuscript.
