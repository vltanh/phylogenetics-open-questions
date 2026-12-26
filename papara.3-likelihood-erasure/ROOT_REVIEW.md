# Coordinating-agent review

## Original model

The reviewer independently inspected the original authors' report,
https://cme.h-its.org/exelixis/pubs/Exelixis-RRDR-2010-9.pdf, especially Equation (1)
and the last-row free-shift rule. The main matrix contains the insertion state,
so consecutive discarded query bases are allowed. The published mismatch and
insertion costs are both 3; a reference-gap run costs 2 initially and 1 per
extension. Free reference overhangs are distinguished from query deletions.
Later PaPaRa versions use different scoring and are outside this result.

## Mathematical review

The reviewer independently derived the conservation identities and excess-cost
formulas for arbitrary query order and lengths. They imply the three regimes in
the paper without a bounded-size assumption. In the tie regime, retained A count
is fixed and any retained C multiplies the secondary likelihood by pC < 1.
The same-parameter improvement excludes every attained joint maximum retaining
C, even when placement parameters are optimized.

The JC invariant was also independently checked: messages have the form
(u,v,v,v), with u > 0 and 0 <= v <= u; edge multiplication and subtree products
preserve it. Consequently pC <= 1/4 for every attachment. The fully observed
score includes null-emission factors for discarded letters. Its neutrality
identity is proved; no claim that it guarantees retention or statistical
consistency is made.

## Independent recurrence check

A separately written free-shift affine dynamic program propagated all optimal
retained-count pairs for every A/C word through length five, reference widths
0..5, mismatch costs 1, 3, and 5, and insertion cost 3. All **1,134 cost and
retention-spectrum cases** agreed with the claimed classification. This
independent check used gap opening 4 and extension 1, additionally checking the
positive-gap argument beyond the manuscript's default 2/1. The checked-in
source-faithful recurrence tests the published 2/1 values.

## Formal and submission status

The paper's trace normalization and recursive JC pruning are explicit. The
production executable and its rejection/retention filters are not formalized or
tested. Lean proof terms are reviewed without compilation or kernel execution;
no executed axiom audit, Comparator, NanoDa, or external submission is claimed.
Final synchronization, metadata, PDF, and archive checks are recorded elsewhere
in this package.

## Final package review

The coordinating agent inspected every rendered page of the five-page paper,
including the final changed theorem-correspondence page. Source synchronization
passed for 31 targets, with identical definitions and theorem headers
and a full proof replay in the independent Solution namespace. The source scan
found no admissions or added axioms in the proof files or Solution.

Metadata passed the official formalization.yaml v0.4 JSON schema at
`99c678e569c7c4c0772db297c5ddd5e4c9b6322e` and the current Palomar
`load_formalization_metadata` contract at
`351a8fde2398f75215fc3e4ada37061d0ef4f151`. Human attribution and automation
provenance are separated; the original-proof source has relationship `other`.
The standalone archive includes the repository license. Its payload and checksum
were rebuilt after these notes and checked against the final source. These are
source and packaging checks; the unexecuted formal gates listed above remain
unexecuted.

## Cross-review

A second research agent independently checked the constructive feasibility
lemmas, both excess identities, all three optimum classifications, the
likelihood argument including pC=0, and same-parameter comparison for global
optimization. The JC recursion, positive denominator, power bound, and
null-emission algebra were also reviewed. No substantive gap was identified.
The sharpness statement was narrowed to recursively generated messages to
match its literal Lean quantifier; the PDF was rebuilt and the changed page
visually inspected. Relevant tactic lemmas were checked in the pinned Mathlib
source. This was another source review, without compilation.
