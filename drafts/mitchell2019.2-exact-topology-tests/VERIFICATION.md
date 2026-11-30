# Verification record

Date: 2026-11-29. Base repository revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Completed

- Primary-source check of the original Section 8 testing questions and equation (4).
- Separate-agent review of the finite expectation induction, replacement monotonicity, and the `div_le_div₀` API. The independent-locus assumptions and each-rival-at-most-one-third restriction were confirmed.
- Mathematical proof of the uniform tail bound and its direct continuous-supremum likelihood model.
- Exact Python checks: 1,330 count states; 2,280 replacement comparisons; 3,731 likelihood grid comparisons; 400 null-tail comparisons; 216 exact p-value level checks; nine nonidentical-locus schedules.
- Static synchronization of ten Challenge/Solution/library theorem signatures and copied definitions.
- Implementation/Solution scan: no proof holes, extra axiom declarations, or `unsafe` declarations. Challenge holes are intentional.
- Metadata validation against the formalization v0.4 JSON schema.
- Five-page PDF rendered and visually inspected after layout completion.
- Submission archive checked against every included source byte, with no build caches or intermediate TeX files.

## Not performed

- Lean elaboration or compilation.
- Kernel inference of theorem axioms.
- Comparator, NanoDa, registry submission, or independent human peer review.

The source is a reviewed **draft**, not a machine-verified proof. Zero source holes does not establish that Lean elaborates it. Commands for the remaining checks are in the README and the submission metadata describes the same scope.

## Formal scope

The concrete finite categorical recursion is formalized, as is the actual likelihood supremum on each ray. The published closed-form MLE and standard multinomial coefficient identity are cited background used by the executable. The Python program is not extracted verified code. All numbered new paper results have matching Lean draft declarations.
