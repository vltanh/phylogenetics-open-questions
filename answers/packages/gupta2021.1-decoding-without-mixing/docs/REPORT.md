# Statement and proof correspondence

Lean models the emitted graph on valid alignments, empirical scores, ordered pair incidences, finite path laws and scalar correlations. It proves the sharp factor, the conditional decoding bound for fixed mode sequences, unconditional Markov bounds, stationary ESS, transient total variation and the finite diagnostic inequalities. The paper interprets the software, conditional law, asymptotic regime and source measurements.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 1 | [Columns](../lean/Decoding/Columns.lean) | `majorityDecoder` |
| Theorem 1 | [Modal](../lean/Decoding/Modal.lean) | `modalCertificate` |
| Theorem 1 | [Incidence](../lean/Decoding/Incidence.lean) | `pairIncidences` |
| Theorem 1 | [Tie](../lean/Decoding/Tie.lean) | `missingSharp` |
| Theorem 1 | [Bare](../lean/Decoding/Bare.lean) | `bareSharp` |
| Theorem 2 | [Matched](../lean/Decoding/Matched.lean) | `matchedPath` |
| Theorem 2 | [Modes](../lean/Decoding/Modes.lean) | `stationaryScalarESS` |
| Theorem 2 | [Majority](../lean/Decoding/Majority.lean) | `conditionalSuccess` |
| Theorem 2 | [Variation](../lean/Decoding/Variation.lean) | `alignmentTVStrong` |
| Theorem 2 | [Variation](../lean/Decoding/Variation.lean) | `alignmentTV` |
| Theorem 1 | [Certificate](../lean/Decoding/Certificate.lean) | `scoreCertificate` |
| Theorem 1 | [Certificate](../lean/Decoding/Certificate.lean) | `sharpTrace` |
| Theorem 1 | [Certificate](../lean/Decoding/Certificate.lean) | `traceCertificate` |
| Theorem 2 | [Certificate](../lean/Decoding/Certificate.lean) | `decoderGeometric` |
| Theorem 2 | [Certificate](../lean/Decoding/Certificate.lean) | `decoderSuccess` |
| Theorem 3 | [Correlation](../lean/Decoding/Correlation.lean) | `pulseLag` |
| Theorem 3 | [Diagnostic](../lean/Decoding/Diagnostic.lean) | `pulseThreshold` |
| Theorem 3 | [Diagnostic](../lean/Decoding/Diagnostic.lean) | `pulseZero` |
| Theorem 3 | [Diagnostic](../lean/Decoding/Diagnostic.lean) | `pulseBounds` |
| Theorem 3 | [Diagnostic](../lean/Decoding/Diagnostic.lean) | `pulseESS` |

## Interpreting the certificates

`scoreAt` and `riskAt` sum by labelled residue. `squareBound` compares the average frequency at a residue with the squared frequencies of its candidate and reference columns. `scoreCertificate` retains the score correction for arbitrary valid outputs. `sharpTrace` implies the discrepancy assertions of `traceCertificate`, including its looser bound of three times the risk. In `missingSharp` the reference starts with an unsupported singleton and has the same bare columns as a sampled path. In `bareSharp` every supported output differs from the reference in its bare columns. `pairIncidences` counts the two orientations of an unordered pair and divides by two.

`Blocks.valid` and `Blocks.path` check order, occurrence counts and prefix agreement. `matchedPath` combines the observed path with strict majorities. `fixedTrace` is the conditional product law given the sequence of modes. `conditionalSuccess` uses the exact bound on the expected multiplier. `decoderGeometric` and `decoderSuccess` integrate over random mode histories. The total variation bound uses the product affinity and the stationary ESS uses the autocorrelation series.

## Scalar diagnostic

`pulseLag` proves the normalized correlation formula for the centered binary trace through lag $4s$. `pulseThreshold` and `pulseZero` identify truncation, and `pulseBounds` and `pulseESS` bound the time sum and the ratio. The paper explains the per-variable integer conversion, the software's default lag range and the HTML summary. The formalization uses real arithmetic. The fixed-mode success bound concerns the alignments retained by the decoder.

The study's recorded aggregates do not specify the joint alignment and mode histories.
