# Verification record

Date: 2026-11-29. Draft status: **source-reviewed, uncompiled**.

## Executed independent checks

`python3 checks/verify.py` passed:

```text
PASS: 12 actual-tree profiles, 74880 trees; 12 raw-urn profiles, 5118 assignments;
5625 exact range/capacity/symmetry profiles; 39 coefficient checks.
```

The 74,880 count is the sum of full labelled-tree enumerations over twelve coverage profiles, not a count of distinct tree objects across all profiles. The largest profiles have eight taxa. The tree checker builds all labelled binary trees, derives the restrictions via split sets, groups by the actual complete observation profile, and counts fibers of size one. It does not use occupied-edge disjointness to decide identification.

The urn checker independently sums bin-assignment weights `∏(1+2·current_load)` and compares the total to the denominator and the monochromatic-bin count to the exact polynomial answer. The two enumerators and the coefficient implementation use different state representations.

The 5,625 profiles have core sizes 3 through 11 and four private-set sizes each in 0 through 4. They check the probability interval, the exact nonzero-capacity threshold, and invariance under reversing color order. Single-color coefficient checks cover sizes 1 through 39 and compare the degree-one coefficient to `(2m−1)!!` and the leading coefficient to 1.

The example `--core 8 --petals 2 3 1 4` returns numerator `52028056080`, denominator `18460681477875`, and reduced probability `1411696/500900325`.

## Source and metadata checks

`lean/scripts/generate_targets.py --check` compares all 25 full theorem signatures, generated forwarding proofs, Comparator targets, and the axiom-audit source. `lean/scripts/sync_challenge_defs.py --check` compares the shared definition block verbatim. `checks/source_audit.py` rejects proof holes and custom axioms outside the Challenge, verifies the pins and file inventory, and checks every theorem target appears in the formalization metadata.

The metadata was checked against the official v0.4 schema obtained from `https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json`. Schema validation checks metadata structure; it does not prove mathematical statements.

Mathlib lemma names used in the factorial and finite-sum arguments were inspected in the source pinned by the reference layout. This is source review, not Lean elaboration. Tactic elaboration and implicit-instance resolution remain subject to later compilation.

## Independent agent review

A separate agent reviewed all 25 proof declarations against the six numbered statements, inspected the finite-instance and dependent-sum constructions, the regrouping argument, and both directions of the capacity criterion. It independently opened the original Steel–Sanderson PDF and verified the cited uniform-insertion and disjoint-edge passages. It reported no blocking mathematical or correspondence discrepancy. This is source review; no kernel-verification claim follows from it.

## PDF checks

The paper was typeset with pdfLaTeX and cross-references resolved on a second pass. All six pages were rasterized and visually inspected. The final log was checked for undefined references and overfull boxes. The source and rendered PDF are included together.

## Not executed

- Lean compilation or kernel checking.
- Comparator/NanoDa execution or an axiom-dependency run.
- Formal verification of graph restriction, graph/history bijections, asymptotic running time, or the Python implementation.
- Human peer review, original-author endorsement, or exhaustive priority verification.
- Palomar submission.

The supplied `Audit.lean` prints axiom dependencies when compiled later. The declared permitted set is Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; no custom axioms occur in the source. The metadata lists that conservative permitted set, not a claimed executed dependency report.
