# Statement and proof correspondence

Lean proves the sharp residue and pair discrepancy bounds, exact majority criterion, conditional success probability, worst history, Markov mixture, reversible balance, stationary scalar ESS, transient total variation and pulse bounds. The paper links the real-arithmetic model to the software and interprets selection based on modes, limiting regimes and study measurements.

| Paper | Library | Declaration |
|---|---|---|
| Theorem 1 | [Columns](../lean/Decoding/Columns.lean) | `majorityDecoder` |
| Theorem 1 | [Modal](../lean/Decoding/Modal.lean) | `modalCertificate` |
| Theorem 1 | [Incidence](../lean/Decoding/Incidence.lean) | `pairIncidences` |
| Theorem 1 | [Tie](../lean/Decoding/Tie.lean) | `missingSharp` |
| Theorem 1 | [Bare](../lean/Decoding/Bare.lean) | `bareSharp` |
| Theorem 2 | [Matched](../lean/Decoding/Matched.lean) | `matchedPath` |
| Theorem 2 | [Modes](../lean/Decoding/Modes.lean) | `stationaryScalarESS` |
| Theorem 2 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `conditionalSuccess` |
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
| Theorem 2 | [Exact](../lean/Decoding/Exact.lean) | `exactDecoderIff` |
| Theorem 2 | [Exact](../lean/Decoding/Exact.lean) | `exactSuccess` |
| Theorem 2 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `blockWinTail` |
| Theorem 2 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `blockTailBase` |
| Theorem 2 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `blockTailStep` |
| Theorem 2 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `worstHistory` |
| Theorem 2 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `historyTilt` |
| Theorem 3 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `pulseModesIndex` |
| Theorem 3 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `pulseSuccess` |
| Theorem 3 | [BlockLaw](../lean/Decoding/BlockLaw.lean) | `finitePulseSuccess` |
| Theorem 2 | [Histories](../lean/Decoding/Histories.lean) | `traceMixture` |
| Theorem 2 | [Histories](../lean/Decoding/Histories.lean) | `markovExact` |
| Theorem 2 | [Histories](../lean/Decoding/Histories.lean) | `markovUniform` |
| Theorem 2 | [Histories](../lean/Decoding/Histories.lean) | `detailedBalance` |
| Theorem 3 | [Histories](../lean/Decoding/Histories.lean) | `pulseProbability` |

## Interpreting the certificates

`scoreAt` and `riskAt` sum by labelled residue. `squareBound` compares the average frequency at a residue with the squared frequencies of its candidate and reference columns. `scoreCertificate` retains the score correction for arbitrary valid outputs. `sharpTrace` implies the discrepancy assertions of `traceCertificate`, including its looser bound of three times the risk. In `missingSharp` the reference starts with an unsupported singleton and has the same bare columns as a sampled path. In `bareSharp` every supported output differs from the reference in its bare columns. `pairIncidences` counts the two orientations of an unordered pair and divides by two.

`Blocks.valid` and `Blocks.path` check row order, occurrence counts and prefix agreement. For a matched optimum with a tied block, changing just that block produces another optimum. A minority match cannot be optimal. This gives the converse in `exactDecoderIff`. The event includes all maximizing paths.

`exactSuccess` factors the event over independent blocks given a mode sequence. `blockTailStep` conditions on the first match. `worstHistory` minimizes the majority probability by taking the lower match probability at every step. `historyTilt` gives a product bound specific to the retained history. `markovExact` averages the exact probability over consecutive mode histories. The conditional argument for positions selected by the modes appears in Section 3 of the paper.

## Scalar diagnostic

`pulseLag` proves the normalized correlation formula for the centered binary trace through lag $4s$. `pulseThreshold` and `pulseZero` identify truncation, and `pulseBounds` and `pulseESS` bound the time sum and the ratio. The paper explains the per-variable integer conversion, the software's default lag range and the HTML summary. The formalization uses real arithmetic. `pulseProbability` gives the mass of the scalar sequence starting in mode zero. `pulseSuccess` uses equal time in each mode and a tilt of two. `finitePulseSuccess` specializes to 120 retained observations and 900 blocks. The success probability is conditional on that sequence.

The study's recorded aggregates do not specify the joint alignment and mode histories.
