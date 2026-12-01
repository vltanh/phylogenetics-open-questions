# Source scope and executed verification

Review date: December 1, 2026. Integration of original PR #313.

The package answers catalogue question `choi2020.1` completely as an
unpublished **Claimed** result. The source asks in Section 6, p.104 whether
the rooted/unrooted YHK cherry total-variation distance is at most the
corresponding PDA distance. The package proves a strict comparison for every
integer n≥4 and an explicit quadratic upper bound tending to zero. The
source's separate pitchfork problem is not part of this question.

## Source and representation fidelity

The primary published source is Choi, Thompson and Wu (2020),
[DOI 10.1016/j.tpb.2020.02.001](https://doi.org/10.1016/j.tpb.2020.02.001).
The published recurrences use cherry count c; Lean uses k=c−1. Rooted
laws start with one cherry on two leaves; unrooted laws start with two
cherries on four leaves. The growth birth coefficient is (n−2c)/d,
with denominator n for both YHK laws, 2n−1 for rooted PDA, and 2n−3
for unrooted PDA. These match the original source and formal definitions.

The previously published probability recurrences and known PDA means are
credited. Lean derives probability-law validity and the mean formulas from
the concrete recurrences. Comparison, normalization, signed identity and
moment formulas are never hypotheses of the final theorem. The graph
interpretation of the published recurrences is background; labelled tree
graphs and the graph-valued growth processes are not constructed in Lean.
This boundary does not leave any part of the literal distance comparison
unanswered at the paper level.

All 38 original theorem/lemma signatures, every mathematical definition,
the independent Challenge and its 18 targets, and the Comparator
configuration remain identical to the immutable imported package. Repairs
change proofs only: induction premise discharge, tactic block scoping,
cast elaboration, finite-sum algebra, denominator normalization, and an
updated ordered-multiplication lemma. The proof follows the accompanying
manuscript's recurrence, signed-gradient identity, centered mean bound and
positive-polynomial separation argument. No mathematical target was weakened.

## Executed checks

| Check | Result |
|---|---|
| Pinned full `lake build` | Passed; Lean 4.37.0-rc1 and pinned Mathlib |
| Original exact target axiom audit | All 18 passed |
| Exhaustive module/Solution audit | 280 declarations passed |
| Permitted dependency set | `propext`, `Classical.choice`, `Quot.sound` |
| Comparator | All 18 original target types accepted |
| NanoDa kernel | Accepted |
| Lean default kernel | Accepted |
| Independent weighted tree enumeration | 847 shapes, orders 4–12 |
| Signed identity exact checks | 13,188 pointwise instances through order 160 |
| Four exact probability laws and comparison | Orders 4–160 passed |
| Symbolic separation polynomial | Exact positive certificate passed |

`checks/kernel-verification.json` records the actual build and kernel
evidence hashes. `lean/scripts/Audit.lean` reproduces both the target
prints and exhaustive axiom audit. `checks/source_audit.json` describes a
separate static/schema check, and `checks/verification.json` a separate
Python run; those scripts do not invoke Lean. Python arithmetic or its
complexity has no formal refinement proof.

## Literature and duplication

The source's PDA-distance formula, mean identities and decreasing YHK
distance are established prior work. The exact signed identity, strict
all-order sandwich and explicit YHK zero-limit proof are the claimed
contribution. Targeted current searches and review of the published 2021
urn follow-up found no complete published answer to this exact comparison.
The imported package map attaches `choi2020.1` only to #313; #315 concerns
the separate pitchfork question. Raw snapshots and this canonical repaired
package are provenance copies of one contribution. See `SOURCES.md`.

This is bounded literature screening, not proof of originality. Local
kernel acceptance checks the formal statements; human peer review and
external registry acceptance have not occurred. The appropriate catalogue
status is **Claimed**, not literature **Solved**. A sharper YHK asymptotic
would be a further question; it is not needed for the comparison proved here.
