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

## Pinned Lean and Comparator

Both the canonical `ExactTopology` library and `Palomar` build with Lean
4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
The ten canonical theorem names and the ten corresponding Solution
declarations use only `propext`, `Classical.choice` and `Quot.sound`.
The default Lean kernel accepted the Solution against the independent
Challenge in Lake Comparator. The local run disabled NanoDa in a scratch
configuration because its executable was unavailable. The supplied
configuration retains NanoDa.

## Formal scope

The concrete finite categorical recursion is formalized, as is the actual likelihood supremum on each ray. The published closed-form MLE and standard multinomial coefficient identity are cited background used by the executable. The Python program is not extracted verified code. All numbered new paper results have matching kernel-checked Lean declarations.

Section 8 proposes the same two null and alternative pairs and suggests its
Theorem 3.1 as a way to approximate their laws. This package gives an exact
finite-sample answer to both testing problems. Equation (4) gives the
ray MLE used in Python. The earlier Sayyari–Mirarab procedure and the
MSCquartets star test use Pearson chi-square calibration for the equal
probabilities null. MSCquartets also implements T1 and T3 goodness-of-fit
tests with the unrestricted simplex as the full model.
[Mitchell et al., Section 8 and equation (4)](https://doi.org/10.1214/19-EJS1576).
[Sayyari and Mirarab, Section 2.2](https://doi.org/10.3390/genes9030132).
[MSCquartets reference manual](https://cran.rstudio.org/web/packages/MSCquartets/refman/MSCquartets.html).
