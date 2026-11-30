# Review record

## Mathematical review

The coordinating agent independently checked the central cut-count proof and the sharp stability argument. The reconstruction uses actual finite trees: a balanced cycle cannot cross a nonzero-charge cut only once; deleting zero-charge edges produces balanced components; recursive residual-word routing gives exactly zero or two crossings on every cut. The literal score expansion then proves the maximum formula, including zero and one edge parameters.

The stability proof uses a realizing cover for each actual tree. Every arc of such a cover crosses only active edges, so its pair factor dominates the complete flow coordinate. This is proved in `flow_le_routed_pair`; it is not assumed in `tree_stability`. Bernoulli's inequality gives the coefficient `n/2` after a separate `Q≤δ` case. The proofs allow distinct topologies and planar leaf orders.

The main theorem statements in the manuscript use the concrete rooted binary model. Standard refinements and the stochastic Fourier interpretation are explicitly separated. The star-family optimality calculation is labeled supplementary rather than being silently included in the Lean stability target.

## Independent checks

The checker uses exact `fractions.Fraction` arithmetic, a recursive routing construction and independent exhaustive permutation enumeration. It includes all small balanced charge assignments on ordered shapes through four labels, sampled larger shapes through six labels, four different groups and weights 0, 1/3, 2/3 and 1. The dynamic program uses independent subset recurrences. Results are in `checks/results.json`.

The source synchronization script verifies six exact target headers and byte-identical canonical definitions in the standalone Challenge, and rejects proof placeholders or custom axioms in the proof library and Solution. The metadata was validated against the official v0.4 schema. These checks do not establish Lean elaboration or kernel acceptance.

## Remaining verification boundary

Lean compilation, executed dependency/axiom checking, Comparator, NanoDa and external Palomar submission were deliberately not run. No independent human review or exhaustive novelty certification is claimed. The next formal step is the prospective sequence in `SUBMISSION.md`.
