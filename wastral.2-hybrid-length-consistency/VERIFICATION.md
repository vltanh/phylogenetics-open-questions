# Verification record

## Status

**Mathematically and source-reviewed, uncompiled Lean proof drafts.** No elaboration, Lean kernel replay, executed axiom audit, Comparator, NanoDa, or external Palomar submission has been run.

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

The complete machine-readable receipt is `checks/verification.json`. These finite checks catch algebraic or implementation errors; the general proof remains the mathematical argument and its Lean proof draft.

The coordinating agent independently wrote and ran `checks/independent_ctmc.py`. It constructs the **25-state literal four-lineage MSC partition process** with rate-one pair mergers and the unrooted pendant-length reward, without using the proposed expectation formula in its transition calculations. Exact symbolic matrix exponentiation passed both rooted species-quartet shapes at multipliers 0, 1, and 2: **six cases and eighteen topology moments**. The multiplier-zero cases are the unweighted boundary; the positive multipliers give positive metric input lengths. This independent test confirmed the moment inputs of both examples.

`python lean/scripts/sync_targets.py --check` verifies **34** exactly synchronized Challenge/Solution target headers, byte-identical shared definitions, the mandatory first-line `module`, a Challenge of 309 lines/11,931 bytes, and zero proof-library/Solution admissions or custom axiom declarations. Intentional target holes occur only in Challenge. These source checks do not establish elaboration or kernel acceptance.

## Independent source review

The coordinating agent checked the literal metric/MSC interpretation, both root-Laplace factors, the exact expectation formula, the two rational examples, the independence assumptions, and the main source-level algebra. The authoring agent checked the associated Mathlib declaration names against the pinned revision and reviewed the generated targets. The PDF, metadata schema, archive integrity, and final branch tree are integration checks recorded by the coordinating agent before delivery.

## Formal boundary

Lean begins with the explicit integrated finite Kingman histories. The probability-space construction, the standard exponential waiting law and elementary integration interpretation, the strong law, and the classical quartet-determination theorem are stated as background in both the paper and metadata. They are not hidden axioms of the Lean library. All new finite history identities, contrast bounds, calibrated gap and mixture theorems, exact witnesses, and deterministic objective statements have matching proof drafts.

The source's older signal-to-noise assertion is not assumed. No finite-sample risk comparison is claimed in this package. Larger-taxon consistency requires a coherent joint observation law having the specified quartet marginals; the explicit corruption construction guarantees this only for four-taxon inputs.
