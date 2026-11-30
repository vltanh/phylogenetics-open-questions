# Verification record

Date: 2026-11-29. Package: `allman2011-clades.8-caterpillar-ideal`.

## Mathematical and source review

The new pseudocaterpillar argument has been reviewed by its authoring agent and
an independent research agent. The independent review checked the cubic inverse,
the seven coordinate-residual certificates, the polynomial-automorphism transport,
and the complete-ideal argument. It independently regenerated all 25 clade
probabilities using the existing set-partition/event-flag recursion and found
exact equality and total probability one. Relevant Mathlib APIs were checked
against pinned `v4.37.0-rc1` sources.

**New Lean sources have not been compiled.** No new kernel verification, executed
axiom-dependency audit, Comparator run, or NanoDa run is claimed. All new proofs
are source-reviewed drafts. The earlier caterpillar modules are retained
unchanged from the verified [PR #13](https://github.com/vltanh/phylogenetics-open-questions/pull/13).
Their historical verification is not attributed to the new files. All retained
caterpillar proof and definition modules were checked byte-for-byte against the
prior branch and are unchanged.

## Executed exact checks

| Command or check | Result |
| --- | --- |
| `python3 checks/verify.py` | PASS: retained caterpillar probability table, affine inverse, all 91 quadratic basis monomials, cubic obstruction and pure-death ODE identities. |
| `python3 checks/verify_pseudo.py` | PASS: 25 probability polynomials from independent partition/event recursion, each with total mass one. |
| Same pseudocaterpillar checker | PASS: rank 11 coefficient matrix, complete affine section, global cubic inverse and both polynomial-chart compositions. |
| Same pseudocaterpillar checker | PASS: all ten coordinate-residual identities for the seven-generator graph ideal; ordinary pullbacks vanish identically. |
| Same pseudocaterpillar checker | PASS: exact generator degrees `6,6,6,4,12,12,2`; 216 exact inverse roundtrips, including equal cherry lengths and nonphysical points. |
| `python3 lean/scripts/sync_challenge_defs.py --check` | PASS: theorem-free shared definition modules and 13 identical Challenge/Solution target signatures. |
| Proof-admission source scan | PASS: no `sorry`, `admit` or additional `axiom` in proof libraries or Solution. The 13 Challenge holes are intentional. |
| Manuscript build and review | PASS: final `pdflatex` passes; 10 pages, no remaining undefined references or box warnings. All pages were rendered and visually inspected; the pseudocaterpillar table was kept with its appendix heading. |

The new probability table is derived by rooted merger histories in
`checks/coalescent_map.py`. Its independent checker uses set partitions and a
clade-event flag, obtains transition weights from the pure-death ODE, and does
not call the rooted-history derivation. All calculations use exact rational
arithmetic. The generator degree check uses unique highest-weight terms to
avoid expanding large ten-variable polynomials; the initial direct full
expansion produced the same degrees and identities.

## Formal boundary

The Lean model is the explicit rational probability table. The continuous-time
MSC probability-space construction is cited background, with two independent
finite checks, and is not mechanized. Syntactic degree bounds are checked by
exact symbolic computation. No optimized-degree, noisy-data accuracy, unknown-
topology, or arbitrary-species-tree theorem is claimed.

The package is prepared for Palomar submission review. Compilation, the executed
axiom audit, Comparator and NanoDa remain pending for the new sources. No external
submission, acceptance, original-author endorsement, or independent human review
is claimed.
