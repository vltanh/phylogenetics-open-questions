# Draft Lean and Palomar source

The project pins Lean v4.37.0-rc1 and Mathlib revision 31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Lean and Comparator compilation were deferred. All eight Solution proofs remain unfinished. The definitions contain no project axioms or proof placeholders.

- Theorem 1 is represented by the normalized determinant path identity for a supplied Markov factorization, and the population quartet score comparison with positive pendant factors and an internal factor strictly between zero and one.
- Lemma 1 is represented by the unit-mass determinant range and its entrywise L1 Lipschitz bound.
- Theorem 2 is represented by interval multiplication and finite descent through an abstract partition index. The interval hypotheses are required on nodes that still contain the target. The concentration argument, construction of the index and connection to empirical alignment data remain manuscript arguments.
- Theorem 3 is represented by the two-law consequences of a total-variation bound. The concrete Markov coupling, product-law distance and its statistical interpretation remain manuscript arguments.

The package under lean/palomar/NonstationaryPlacement gives the Challenge, Solution, Comparator manifest and versioned metadata. The standalone archive includes the draft paper and exact reference implementation.
