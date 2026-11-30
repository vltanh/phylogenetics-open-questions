# Verification record

**Status: source-reviewed complete draft; no Lean compilation.** This follows the
requested workflow. No executable axiom audit, Comparator/NanoDa check, human
peer review or Palomar submission has occurred.

## Mathematical and source review

The authoring agent and a separate reviewing agent checked the restriction
cases, once-only charging, Bellman optimum, anchor unfolding, exact full-score
residual and polynomial four-ranking reduction. The reviewer compared relevant
finite-set/list APIs with the source of the pinned Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

A further independent agent reviewed the exact reduction without authoring or
editing it. Its [targeted review](docs/independent-review.md) records the checked
cases and found no concrete mathematical or obvious source-level defect. That
review did not check the final generated submission files or execute Lean.

Review corrections incorporated before packaging:

- Candidates may put the anchor inside the order. The proof now explicitly
  unfolds both sides and compares all opposite-side pairs.
- The all-taxon score is expanded from selected hybrid, anchor and variable
  subsets; the coefficients `K²,K,K,1` are derived by finite sums.
- The algorithm's target is the actual weighted quarnet-row objective; a
  generic Bellman recurrence alone is not used as its proof.
- The numerical theorem covers nonnegative weighted frequency observations.
  It does not assert that every arbitrary cost table is representable by such
  observations.
- The paper distinguishes streaming memory from the prototype's retained
  `O(Md)` rank maps, and constrained-candidate hardness from unrestricted median
  hardness.
- A reverse equality transport in the list-prefix proof was corrected.
- General attachment counts have an explicit four-factor Cartesian-product
  theorem; the detailed raw taxon sum specializes to the reduction family.

The formal representation is a cyclic attachment word and its explicit
four-taxon normal forms. The paper proves why those normal forms are the
restrictions of the constructed mixed graph. The Lean source is not a general
graph-pruning library. The complexity interpretation uses published Kemeny
hardness; no imported formal `NPComplete` development is claimed.

## Independent finite checks

`checks/verify.py` uses only the Python standard library. Its graph oracle builds
actual mixed gall graphs with pendant trees, deletes unselected leaves, removes
degree-two hybrid vertices, suppresses ordinary degree-two vertices and
contracts small cycles. It then compares canonical graph signatures with the
middle/split formula, independently of the subset solver.

| Check | Saved successful count |
| --- | ---: |
| Literal graph quartet restrictions | 906 |
| Full graph-pair distance comparisons | 582 |
| Dynamic-program optimum versus complete permutation search | 18 |
| Anchor unfolding comparisons | 1,740 |
| Full clone-reduction instances | 8 |

Median comparisons include up to seven ordinary ports. The output is recorded
in `checks/verification-results.json`. These checks are finite evidence; the
uniform proofs are in the paper and Lean draft. Minor API validation fixes
following this run reject duplicate right-hand orders and noninteger attachment
sizes, and count only the profile's actual port labels in the reported taxa.

## Package checks

`lean/scripts/package.py --check` compares all copied definitions and 19 target
statements against their source. It regenerates both Challenge and Solution
from the same declaration text. Challenge imports Mathlib only; Solution imports
the proof library. The comparator allowlist contains only standard axioms.

`lean/scripts/static_audit.py` checks those generated files, scans the development
and Solution for admissions/custom axioms, checks the Challenge's deliberate
hole count, verifies local imports and immutable dependency pins, and records
source hashes. It does not elaborate Lean terms or establish their types.

The metadata was validated against the official
[`formalization.yaml` v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json).
The LaTeX manuscript was built and all seven pages visually reviewed; a figure
label overlap was corrected. LaTeX compilation is independent of Lean and does
not verify the mathematics.

## Pending external checks

The README lists the Lean build, axiom audit and Comparator commands. Their
results must be reported before describing the development as kernel-verified.
Source review and static scans are not substitutes for those checks.
