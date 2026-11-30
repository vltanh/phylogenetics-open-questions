# Verification record

**Status: Partial.** The exact calibration and discrepancy results concern a constrained CFN quartet with known equal pendant fidelities. Unrestricted branch fitting and the authors' typical-data asymptotic approximation remain open.

## Completed

- Mathematical derivation checked against the concrete CFN pruning formula.
- Supporting source identifiers inspected in Mathlib where needed; no compiler
  was run.
- Source alignment script checks independent copied definitions, exact theorem
  signatures, allowed Comparator axioms, enabled NanoDa configuration, pinned
  Mathlib revision, and absence of implementation/Solution proof holes.
- Exact Python checks passed:
  - 15 representative class identities and three strictly positive 16-pattern
    distributions from independent hidden-state summation.
  - 2,373 full-pattern profile/selector cases, including star ties and endpoint
    optima.
  - 375 optimized full-bootstrap calculations against direct five-category
    enumeration and exact rational profile maximization.
  - 164 informative-only resampling recursions, each compared across three
    admissible model parameter settings.
  - 160 all-length and exponential discrepancy-family checks.
- Paper's formal scope and limitations are recorded in `theorem-map.md`.

## Integration review — 29 November 2026

A second research agent reviewed the complete profile selector, the recursive
bootstrap-to-binomial bridge, the central tie-event bound, and the full-pattern
algorithm. Relevant Mathlib signatures were inspected. That review caught a
product-reassociation issue in `tie_event_lower`; an explicit `calc`/`ring` step
now groups the powers before applying `mul_pow`.

The integrating agent reran the exact checks and all 31 target-alignment checks,
validated metadata against the official v0.4 JSON schema, and built and visually
inspected all six PDF pages. No overfull boxes or unresolved references remain.
These are source and mathematical checks; Lean compilation remains outstanding.

## Not performed

Lean compilation/elaboration, Lean kernel and axiom checking, Comparator or
NanoDa execution, and external Palomar submission were omitted. No successful
machine-verification receipt is implied by source hygiene or finite checks.
The files are a **source-reviewed, uncompiled research and submission draft**.

## Reproduction

```sh
python checks/verify.py
python lean/scripts/check_sources.py
```

The test programs use only Python's standard library. The Lean project is
pinned to `leanprover/lean4:v4.37.0-rc1`; Mathlib commit is
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Explicit status revision

The continuation marks this question **Partial** in the README, manuscript and PR.
The mathematical statements and Lean source are unchanged. The PDF was rebuilt
and all rendered pages were inspected after adding the visible status label.
The archive was regenerated and checked byte-for-byte before publication.
