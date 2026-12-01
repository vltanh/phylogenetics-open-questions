# Verification record

Initial source review on 29 November 2026. Pinned verification on 30 November 2026.

The manuscript and Lean sources have been reviewed by agents. The parent agent
independently checked the closed inverse formulas against the published Table 2,
the root-label correspondence, the radicand identity, and the stated literature
boundary. No independent human review is claimed.

## Mathematical checks actually executed

`python checks/verify.py` checks:

- all 15 literal binary quintets and 120 two-tree empirical mixtures;
- 65 exact symbolic identities, including the three-coordinate caterpillar map;
- 81 exact rational Kingman models over all three rooted shapes, constructing
  the gene-tree law from lineage-count transitions and uniform merger choices;
- all 105 labelled positive rooted decoder inputs;
- all 15 distance equalities and the unequal split probabilities for the literal
  six-taxon witness.

The Kingman calculation uses `fractions.Fraction`, and the symbolic identities
use SymPy. Graph distances are independently computed from literal adjacency
graphs. The all-root decoder experiment uses floating-point residuals on exact
model-generated inputs; it does not prove numerical stability.

## Package checks actually executed

`python checks/check_package.py` checks exact synchronization of canonical
definitions and all 19 Challenge/Solution interfaces, scans comment-stripped
proof source for `sorry`, `admit`, `axiom` and `native_decide`, checks that Solution
does not import Challenge, and validates the metadata against the official v0.4
schema. The only proof holes are the 19 deliberate Challenge placeholders.

The manuscript PDF was rendered and visually inspected. The TeX log contains
no overfull boxes. The package builder compares every archived file byte-for-byte
with its source and records SHA-256 digests.

## Pinned Lean verification

`lake build` passes with the pinned Lean and Mathlib versions. The shipped
Comparator configuration checks all 19 Challenge/Solution targets successfully
with the Lean default kernel and NanoDa. The supplied axiom audit covers 68
library and Solution declarations. Their only axiom dependencies are
`propext`, `Classical.choice`, and `Quot.sound`.

The stochastic derivation of the MSC probability maps and the published
unrooted-topology theorem are external literature dependencies. Neither is
represented by an added Lean axiom. The submitted formal targets concern the
explicit maps, finite tree encodings, and algebraic claims in the paper.
