# Verification record

## Executed checks

`python3 checks/verify.py` performs exact rational tests of the block-event
generator, mass conservation, size/rate bounds, independent combined and
uncombined generator expansions, adaptive-uniformization transition kernels,
and finite probability-separation certificates. Its complete deterministic
output is `checks/results.json`.

`python3 lean/scripts/sync_submission.py --check` checks all 17 independent
Challenge/Solution target signatures, all 16 shared semantic definitions,
Comparator's inventories, and the audit source. The separate reference-layout
`sync_challenge_defs.py --check` also checks the shared-definition block.
The checker scans the library and Solution for admissions, custom axioms, unsafe
declarations, and native decision procedures. None are present. Challenge
placeholders are deliberate benchmark specifications, not solution proofs.

## Source review

The proof and paper were reviewed by the writing agent and independently by
the coordinator and another mathematical agent. Review followed the full
generator-to-distribution argument and the finite signed-law strengthening.
The Taylor remainder, iterated-derivative locality, open-set differentiability
successor, summability comparison, and convergence APIs were checked against
Mathlib source at commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the manifest's pinned
`v4.37.0-rc1` revision.

The main potential semantic gap—assuming a factorial derivative bound rather
than deriving it—is avoided: the transition interface assumes only the standard
finite backward equation, and the complete ladder and bound are proved from
finite generator expansions. Path-space construction is identified as cited
background instead of being silently included in formal coverage.

## Not executed

Lean elaboration/compilation, kernel checking, `#print axioms` execution,
Comparator, and NanoDa have **not** been run. The file `lean/scripts/Audit.lean`
is supplied for a future kernel audit. The permitted baseline axioms are
`propext`, `Quot.sound`, and `Classical.choice`; the actual compiled axiom
closure has not been measured. Source review can miss elaboration errors.
This is a verified-at-source-level draft, not a claimed kernel-verified proof.

The rational checks concern finite examples. They neither prove the general
theorem nor certify research novelty; the mathematical proof and documented
prior-work audit serve those separate purposes.

## Coordinating package review

The final five-page PDF was rendered from the supplied TeX and visually reviewed on
every page. There are no overfull boxes or unresolved LaTeX references. The metadata
passes the included official v0.4 JSON schema. `checks/package_report.json` records
static target-header parity, pinned dependencies, source hashes, and the explicit
uncompiled status. The archive builder verifies byte-for-byte contents and SHA-256.
A separate research agent reviewed the Taylor and evolution source/API chain and found
no substantive issue; no compilation or independent human review was performed.
