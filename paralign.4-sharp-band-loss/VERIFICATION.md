# Verification record

## Mathematical and model review

The authoring agent checked all nine mode/operation cases for both potentials,
the boundary `j=(R+1)k`, arbitrary local starts, empty paths, terminal gap runs,
the gap-opening convention, and both attaining endpoints. The proof uses no
probabilistic or external mathematical premise. The coordinating agent separately
checked the potentials/model and independently confirmed 99 best-translated-band
instances for the fixed `R=3` scoring scheme before the package was prepared.
Its final review is recorded separately in `ROOT_REVIEW.md` when present.

All results in the manuscript are finite; asymptotic language is an interpretation
of the explicit reciprocal-factor theorem. Scoring is **exactly** match +1,
mismatch -R, opening R-1, extension 1. The formal statement does not silently assume
the desired optimum, a bounded number of gaps, or a fixed starting position.

## Executed independent checks

`python checks/verify.py` produced `checks/results.json`:

| Check | Count |
| --- | ---: |
| Literal affine Smith-Waterman full instances | 48 |
| Band instances, each over every translation | 480 |
| Integer-target inversion comparisons | 4,824 |
| Explicit witness alignments | 480 |
| Literal finite paths enumerated without DP | 325,130 |
| Exhaustive path instances | 4 |
| Potential edge inequalities checked in both potentials | 21,600 |
| Reciprocal-factor integer certificates | 2,280 |

The DP and literal path enumeration are independent implementations. Neither uses
the potential formula to optimize. The finite checks alone do not establish the
unrestricted theorems.

## Static Lean and package checks

- Eighteen Challenge target headers are byte-identical to the corresponding
  Solution headers. Shared definitions are copied exactly.
- Solution is a complete replay of the source proof files under the Challenge
  namespace. This avoids an unjustified identification between separately declared
  inductive types.
- Proof sources and Solution contain no `sorry`, `admit`, added `axiom` or `unsafe`
  declarations. The 18 intentional holes are confined to Challenge.
- Lean v4.37.0-rc1 and Mathlib commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned in the project/manifest.
- Targeted Mathlib source inspection was available for API review. It is not
  elaboration or kernel verification.
- The formalization metadata passes both the official v0.4 schema and the current
  Palomar submission metadata contract.
- The five-page PDF was built with pdfLaTeX, rendered with Poppler and visually
  inspected. The final layout has no overfull text boxes.
- Archive members are checked byte for byte against current source files and the
  payload checksum manifest.

## Not executed / not claimed

No Lean compilation, kernel checking, actual `#print axioms` execution, Comparator,
NanoDa, external Palomar submission, independent human review, or exhaustive
novelty certification was performed. Metadata omits unmeasured actual axiom lists;
the Comparator configuration lists only its intended permitted standard axioms.
The proof status is **source-reviewed, uncompiled draft**.
