# Verification record

## Status

**Mathematically reviewed and Lean verified.** The pinned build and axiom audit checked 222 local declarations. Comparator accepted all 53 targets with Lean, NanoDa and verified con-ron. The file `checks/integration-verification.json` records the original static review.

## Passed checks

`python checks/verify.py` passed **40,875 exact rational checks**:

| Check | Count |
| --- | ---: |
| Literal lineage-partition root moments | 21 |
| Balanced integrated histories | 175 |
| Caterpillar integrated histories | 175 |
| Conditional channel probabilities | 1,485 |
| Calibrated support-score gaps | 10,890 |
| Tilted mass normalization/dominance samples | 5,940 |
| Literal hybrid-score gap identities | 11,880 |
| Positive support-to-hybrid implications | 9,216 |
| Exact rescue witness | 3 |
| Exact correlated-rate reversal | 4 |
| Literal finite-coordinate objective comparisons | 1,086 |

The complete machine-readable receipt is `checks/verification.json`. These finite checks catch algebraic or implementation errors; the general proof remains the mathematical argument and its Lean proofs.

The coordinating agent independently wrote and ran `checks/independent_ctmc.py`. It constructs the **25-state literal four-lineage MSC partition process** with rate-one pair mergers and the unrooted pendant-length reward, without using the proposed expectation formula in its transition calculations. Exact symbolic matrix exponentiation passed both rooted species-quartet shapes at multipliers 0, 1, and 2: **six cases and eighteen topology moments**. The multiplier-zero cases are the unweighted boundary; the positive multipliers give positive metric input lengths. This independent test confirmed the moment inputs of both examples.

`python checks/verify_weighting.py` adds **1,218 exact checks**: 18 symbolic identities for density transforms, normalization, conditional derivative and floor, cutoff integrals, and the sharp calibrated-channel witness; and 1,200 exact finite-probability association identities. It separately passes **15 numerical quadrature cases**, at 60-digit working precision and comparison tolerance `1e-40`: exponential, reciprocal, short cutoff, clipped noisy estimated length, and increasing tail cutoff weights at `f = 0.2, log(2), 2`. The three tail-cutoff cases verify a correct support winner and a strict weighted reversal using the literal score matrix. Numerical quadrature is cross-checking, not certified interval arithmetic. The receipt is `checks/weighting-verification.json`.

`python lean/scripts/sync_targets.py --check` verifies **53** exactly synchronized Challenge/Solution target headers, byte-identical shared definitions, the mandatory first-line `module`, and zero proof-library/Solution admissions or custom axiom declarations. Intentional target holes occur only in Challenge. The pinned build and Comparator also check these targets.

## Independent source review

The coordinating agent checked the literal metric/MSC interpretation, both root-Laplace factors, the exact expectation formula, the two rational examples, the independence assumptions, and the main source-level algebra. For the extension, both the coordinating agent and a separate research agent independently reviewed all of `Density.lean`, `Weighting.lean`, and `WeightRegion.lean`, including the actual Bochner-integral linearity/positivity APIs at the pinned Mathlib revision. They checked the radical threshold channel, its valid parameter interval, both rival comparisons, the sharp equivalence, and the estimated-length conditional-independence boundary. An explicit measure argument was added to two `integral_nonneg` calls during this source audit. The authoring agent reviewed generated targets and shared definitions. PDF, metadata schema, archive integrity, and final branch-tree checks are recorded separately by the coordinating agent after integration.

## Formal boundary

Lean begins with the explicit integrated finite Kingman histories and the displayed density functions. It now proves actual probability-measure integral inequalities, including Chebyshev association, nonincreasing-weight contrast dominance, the positive contrast floor, cutoff purity, affine score integration, support preservation, and monotone estimated-length kernels. These are not finite-table stand-ins for integration. The sharp universal-weight criterion is proved for the literal calibrated three-state channel and verifies the other rival in its counterexample.

The MSC probability-space construction, standard waiting laws, elementary Laplace/cutoff integration, uniqueness-based identification of the actual density, conditional-expectation reduction of the noisy observation kernel, strong law, and classical quartet determination remain explicit analytical bridges. In particular, the integral preservation theorem states the mean-contrast identity as a hypothesis; no omitted bridge is inserted as an axiom. All exported proof targets correspond to the paper's finite, pointwise, measure-integral, channel, or objective statements. The general-density and noisy-model interpretation is not claimed fully formalized.

The source's older signal-to-noise assertion is not assumed. No finite-sample risk comparison is claimed in this package. Larger-taxon consistency requires a coherent joint observation law having the specified quartet marginals; the explicit corruption construction guarantees this only for four-taxon inputs.
