# Lean and Palomar draft

The Lean project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The project and Comparator are uncompiled. Every theorem in the Solution still has a `sorry`. Definitions contain no placeholders or project axioms.

- Theorem 1 supplies the positive weights on the prefix lattice. The Lean branch factors, renewal weights, zero-family geometric sum and distinct survivor and newborn kernels use those definitions. Verification of the history-to-path bijection and linkage of branch probabilities to the continuous-time process remain paper-level.
- Theorem 2 supplies the exact marked power law and maximizers. The Lean statement targets the algebraic equivalence of the staged contraction and its explicit predecessor sum, including the maximum-and-count version. The draft models bits by Boolean functions. Prefix scheduling, arithmetic cost and random traceback are still manuscript arguments.
- Theorem 3 uses the same staged contraction for the binomial terms. Lean states the equality for the continuation vector with the common newborn emission left outside.
- Theorem 4 applies the finite powered-mass lemma with either likelihood threshold. The path count from the prefix lattice is in the manuscript.
- Theorem 5 constructs replacements within a specific TKF91 star. The Lean draft states the sum over Boolean replacement choices and the mass bound under the proved injection. Small-time limits, uniqueness and conversion to probability over repeated draws remain manuscript arguments.

`lean/palomar/FactoredStar/` contains the Challenge and Solution statements, Comparator settings and formalization metadata. The standalone archive also carries the paper and exact rational checks.
