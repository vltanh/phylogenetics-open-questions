# Verification record

Date: 29 November 2026 (Chicago).

## Status

**Result status: Claimed** for the precise four-state extension in
`hendy2003.4`, retaining the original homogeneous molecular clock.

**Complete uncompiled proof drafts, mathematically and source reviewed.**
No Lean invocation, elaboration, kernel check, `#print axioms` execution,
Comparator run, NanoDa run or Palomar submission has been performed.
Independent computations cannot establish that Lean will accept the sources.

Implementation and Solution contain no `sorry`, `admit`, custom `axiom`,
`unsafe`, or `native_decide`. The independent Challenge has exactly its 36
intentional proof placeholders. Mathlib and Lean are pinned to the same
versions used by the reference layout. Comparator permits only `propext`,
`Quot.sound` and `Classical.choice`, and enables NanoDa for the later check.

## Completed exact checks

- Nine explicit finite latent experiments across alphabet sizes 2, 4 and 8:
  normalization, direct independent-draw enumeration versus pruning, cell mass,
  equal-arm swap symmetry and autocorrelation dominance.
- 324 invariant-cell count/difference cases, including absent categories,
  compared with every feasible point on an independent denominator-eight grid.
- 81 four-state count vectors with entries 0--2: the pooled answer versus all
  eight possible root-containing average subsets and a feasible grid.
- 81 exact JC pair cases: correct squared-fidelity autocorrelation, exact
  clipped maximum, and comparison against pooled bounds and several rational
  fidelity grids.
- 25 exact recoveries of the binary correction identities.
- Twelve actual five-leaf CFN/JC/K2P/K3P likelihood comparisons, using direct
  conditional Markov pruning. Each includes one-step bounds with **actual**
  marginal laws and recursive bounds under fixed and optimized deletion order.
- A positive JC unequal-arm counterexample: actual pattern probability
  `263/2000` exceeds the invalid equal-arm bound `11/100`.
- A 16-site five-leaf example with an actual finite-positive JC clock
  incumbent about 28.439 times a rejected topology's bound.
- The input parser rejects Boolean `alphabet_bits` instead of interpreting
  it as the integer one.

Commands:

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```

`source_audit.py` checks every target header against implementation, Challenge,
Solution and target manifest; verifies section variable contexts; compares
the shared definition block literally; checks proof-source hygiene and strict
Comparator configuration; and verifies the pinned Mathlib commit.

## Review focus

The parent independently source-reviewed the finite Markov bridge, handling
of zeros in the logarithmic certificate, invariant-cell averaging, maximal
average pooling proof, exact JC clipping and realization, marginal exponent
regrouping, and the one-step pruning certificate. No mathematical defect was
identified in these reviews. Elaboration remains untested.

A second research agent independently reviewed the binary and JC sources and
the recursive implementation, including endpoints, count projections, the
ordered-pattern scaling and minimization over deletion orders. That review
found no substantive mismatch; its Boolean input-type finding was fixed and
checked directly.

The original binary correction is compared using one factor per complementary
pair, matching the explicit five-leaf Equation (14). The general Equation (9)
transcription can appear to enumerate both representatives, so the counting
convention is stated explicitly.

## PDF review

The final PDF has seven pages. It was built twice with `pdflatex`, rendered
to page images with Poppler, and all seven pages were visually inspected.
The final log has no unresolved references or overfull boxes. Equations,
the theorem correspondence table and references are readable without clipping.
The complementary-pair convention and fixed-probability-law hypothesis are
present in the rendered paper. Building the paper did not invoke Lean.

## Final integration review

The coordinator reran all three commands above successfully and checked the
36 metadata entries against the target manifest. The metadata also passed
the official Palomar v0.4 JSON schema. All seven rendered pages were reviewed
again, and the PDF contains embedded fonts. The deterministic submission
archive was checked byte-for-byte; the PR contains only this question's
directory. These checks do not change the uncompiled Lean status.

## Closure assessment

The continuation review compared the catalogue wording with the original
paper: p. ii67 imposes the clock, p. ii71 requests JC/K2P/K3P extensions, and
p. ii72 lists clock violations separately. The arbitrary-taxon theorem covers
all three requested four-state models under that original assumption.
The recursive pruning certificate and exact rational implementation realize
the intended use. No further proof obligation was identified within that
specific extension request. The status is therefore Claimed, not Partial.
Unknown novelty, untested elaboration, unrestricted unequal-arm models and
full tree-search optimization remain separate limitations. This review
changed scope labels and explanatory text; it did not change any theorem.
The 36-target source audit and definition synchronization passed again.
The seven-page PDF was rebuilt and visually reviewed after adding the status;
the correspondence table is kept together and the log has no overfull boxes
or unresolved references. The v0.4 metadata schema remains satisfied.
