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
- The formalization metadata passes the official v0.4 JSON schema.
- The five-page PDF was rebuilt with Tectonic and rendered with Poppler.
- Archive members are checked byte for byte against current source files and the
  payload checksum manifest.

## Lean verification

The pinned project build and target audit passed. The enforcing dependency audit
checked 414 declarations and permitted only `propext`, `Quot.sound`, and
`Classical.choice`. The sandboxed Comparator checked the separately exported
Challenge and Solution. It accepted all 18 matching statements, their dependencies,
and the default Lean kernel replay. NanoDa was disabled for this local run.

The verified scope is the exact worst-case score theorem and its finite
consequences for the stated match, mismatch, and affine gap scores. Rognes's
protein benchmarks used BLOSUM scoring. The repository record is Partial because
the original question asks about practical database search speed and sensitivity.
