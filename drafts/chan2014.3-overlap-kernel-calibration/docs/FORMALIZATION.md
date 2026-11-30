# Paper and Lean fidelity

**Status: source-reviewed draft; not compiled or kernel-verified.** The intended theorems contain proofs throughout. Source scanning found no `sorry`, `admit`, `sorryAx` or custom axiom declarations outside the independent Challenge. This fact alone does not imply the source elaborates.

## Concrete definitions

`Defs.lean` defines four DNA states, the exact Hadamard characters, finite uniform expectations, the literal product transition law, overlapping windows, profile sums, XOR convolution, Hamming distance, Hamming-ball features, eigenvalues and bisection. These definitions are copied verbatim into the independent Challenge under the same `KernelCalibration` namespace. The Challenge imports only Mathlib. The Solution imports `KernelCalibration.Main`; it does not import the Challenge or redefine the canonical objects.

The original Hamming-ball convention is connected explicitly by `base_xor_zero_iff`, `degree_xor_hamming`, and `ball_feature_is_mismatch`. The model-to-spectrum bridge is proved, not an assumed interface: four-state character identities are tensorized; literal transition expectations yield the noise eigenfunctions; Fourier expansion of actual windows yields the pooled coefficients.

## Numbered statement map

| Paper result | Files and exported claims |
|---|---|
| Lemma 3.1 | `Fourier.lean`: orthogonality, inversion, literal noise eigenfunction, exact vector moment |
| Theorem 3.2 | `Windows.lean`: profile coefficients, degree bound, profile moment; `Signal.lean`: nonconstant-energy equivalence, strict decrease, constant zero signal |
| Proposition 3.3 | `Overlap.lean`: interval intersection count, Gram sum of squares, positive definiteness for positive window count |
| Theorem 4.1 | `Windows.lean`: distinct translated patterns and character moment; `Convolution.lean`: exact convolution profile moment |
| Lemma 5.1 | `Eigenvalues.lean`: polynomial enumerator, ball eigenvalues, multiplicities; `KrawtchoukOne.lean`: weight-one telescoping identity |
| Theorem 5.2 | `Convolution.lean`: literal Hamming feature and full-radius collapse; `Eigenvalues.lean`: closed weights and moment polynomial; `Calibration.lean`: positive linear coefficient and strict decrease |
| Theorem 6.1 | `Calibration.lean`: inverse existence, strictness/uniqueness, deterministic error bound, bisection containment and width |

`palomar/KernelCalibration/targets.json` lists 31 exact target declarations with source locations and their paper roles. `sync_challenge_defs.py` extracts headers directly from the library, producing byte-identical Challenge and Solution statements. The same target list generates Comparator configuration and `Audit.lean`. Every numbered mathematical result is covered by the listed declarations, sometimes as the conjunction of separately exported parts.

The general feature theorem identifies strict calibration with nonconstancy of the realized full profile. Its interface does not quietly replace that condition with a stronger unproved local-feature condition. The overlap Gram theorem is separately stated and proved; a fully formal trimmed-shape dictionary refinement is not claimed.

## Normalization conventions

The paper and source normalize each Fourier coefficient by `4^k`. `mismatchWeight` includes a degree-zero value, but `curve` multiplies it by `1-rho^0 = 0`. The prototype stores that irrelevant coefficient as zero. Positive-degree coefficients, moment values and inverse brackets are identical.

Many finite-sum identities in Lean hold algebraically for every real `rho`. Their probabilistic interpretation in the paper is restricted to `0 <= rho <= 1`, and `transition_nonnegative` and `transition_sum` justify that restriction. Some monotonicity statements are stronger than the paper and hold on the whole nonnegative axis.

The paper writes vectors indexed by a finite dimension. The convolution proof uses the equivalent finite template index set `Word k` directly. No loss of features or changed distance is involved.

## Review performed

The authoring agent reviewed definitions, normalization factors, finite-sum proofs, bounds and the paper interface. The parent agent independently reviewed the Fourier/window/convolution mathematical chain and supplied a separate telescoping proof for the first ball eigenvalue. A separately written script evaluated the actual feature distances for all small sequence pairs and checked exact rational expectations. These are mathematical/source reviews and exact examples, not an independent Lean kernel run or human peer review.

The primary checks compare fast transforms against direct character sums of full literal profiles. They include signed features where overlapping windows contribute both positive and negative cross terms, preventing an accidental independence simplification from passing unnoticed. The independent large enumeration does not import the prototype or the primary test code.

## Pending execution and excluded refinement claims

Lean compilation, inferred axiom audits, Comparator and NanoDa have not been executed. The `permitted_axioms` list is a proposed acceptance policy, not a measured dependency list. The metadata deliberately does not list unmeasured inferred axioms. `Audit.lean` provides the exact future `#print axioms` commands for all 31 core results.

The user requested a draft without requiring compilation. The package preserves that boundary explicitly: no successful build or kernel-verification receipt is invented. A future compilation may require syntax, API or tactic repairs before submission execution.

The Python trimmed-key storage optimization, arithmetic-operation counts, extraction implementation, and floating-point logarithm are not formally refined against the Lean definitions. Their mathematical formulas are stated in the paper; independent exact tests exercise the implementation. Only rational polynomial coefficients and brackets are claimed exact in the executable output.

No external Palomar submission has been made by creating this package. Schema conformance and archive completeness are separate from successful formal checking and acceptance.
