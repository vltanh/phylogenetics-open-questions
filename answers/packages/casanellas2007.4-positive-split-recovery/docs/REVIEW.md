# Review and limits

The mathematical review checks the two-sided log-Fourier inverse, zero-coordinate normalization, support and sign characterization, hidden-flip factorization, repeated-mask aggregation, four-state inverse and inadmissible positive-eigenvalue example.

The Lean review covers recursive cubes, induction, the XOR change of variables, logarithm and exponential identities and the correspondence of Challenge and Solution.

**AI reviewed and Lean verified.** The pinned Lake build passes. The transitive axiom audit of the library and Solution found no dependencies outside `propext`, `Classical.choice` and `Quot.sound`. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Fourier inversion and positive group-based recovery have prior literature. The bibliography credits the source article in *Advances in Applied Mathematics* 14 (1993), 200–216. The formalization excludes general-Markov recovery, sample complexity and model selection.
