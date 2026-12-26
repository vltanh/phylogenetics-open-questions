# Paper–Lean correspondence

All listed declarations have explicit proof terms in the substantive modules.
This is a source review, not a report of successful Lean elaboration or kernel
checking. The independent Challenge repeats the definitions and target
signatures; the Solution imports the substantive proof and restates each
target literally. `lean/scripts/prepare_palomar.py --check` checks that copy.

| Paper statement | Substantive declarations | Proof correspondence |
| --- | --- | --- |
| Lemma 1, degree separation | `PartitionIE.degree_rigidity` | Coverage gives total multiplicity at least `c`; an excess forces encoded degree above the target; equality forces each multiplicity to be one. |
| Theorem 2, coefficient identity | `PartitionIE.signedPolynomial_eq_covers`, `coefficient_eq_count`, `coefficient_pos_iff`, `algebraicCosts_eq_feasibleCosts` | Expand the real polynomial product; apply Mathlib's finite inclusion–exclusion identity to missing elements; use degree separation; count surviving plans. |
| Proposition 3, MinIS cost specialization | `TripletMin.local_coefficient_iff_unordered_partition`, `local_plan_iff_unordered_partition`, `unordered_partition_padding`, `planBlocks_partition`, `proper_partition_card_ge_two`, `joinScore_eq_sum_planBlocks` | Choosing one representative component per block provides distinct padding slots; unpadding gives disjoint nonempty blocks, proper merges force at least two blocks, empty costs vanish, and the sum agrees exactly. The coefficient identity then refers directly to unordered root partitions. |
| Proposition 4, witness decision | `PartitionIE.witness_split_iff` | A membership bit is either true or false; restrict one slot's allowed family. Repeating the decision `rc` times is the finite self-reduction described in prose. |
| Theorem 5, finite work | `TripletMin.component_count_le`, `subset_weight_sum`, `finite_work_bound`, `charged_work_bound` | Disjoint nonempty component sizes sum to the taxon count; compare powers termwise; expand `(1+2)^n`; multiply by a nonnegative common charge. |
| Corollary 6, additional triplets | `TripletMin.additional_order_iff`, `additional_equality_iff` | Subtract the fixed input size, with explicit lower-bound hypotheses preventing natural-number truncation. |

The `PartitionIE` definitions model a universe `Fin c`, an arbitrary number
`r` of ordered slots, arbitrary allowed families and nonnegative natural
weights, and polynomials over the integers. Empty blocks, forbidden full
unions, and slot-dependent restrictions are explicit. The substantive proof
does not assume coefficient counting or optimization as an oracle.

## Adopted background and algorithmic boundaries

The paper adopts the published component-partition recurrence and tree
interpretation of Jansson–Rajaby–Sung (2018), based on Semple (2003). The
formal `stepCosts` is the set of bounded attainable scores of precisely these
component plans. Choosing its minimum is therefore the recurrence evaluation.
The raw-tree characterization, construction of Aho components, root-triplet
count formula as a statement about literal trees, and transfer back to literal
tree optima are cited background and are not reproved in Lean.

The `charged_work_bound` theorem proves the finite numerical summation given
an explicit per-state charge bound. The paper derives the polynomial charge
from zeta transforms, polynomial degree, and coefficient bit lengths. Lean
does not formalize an instruction semantics, the transforms, integer radix
encoding, bit complexity, or execution of the Python program. The reported
Python checks directly enumerate literal trees and partitions to test those
separate implementation claims.

The minimum-value and witness-recovery statements use the full feasible-cost
identity; no abstract `CorrectSolver` premise is substituted for that identity.
The adopted recurrence and runtime accounting are identified as such in the
paper, metadata, and README. No end-to-end program verification is claimed.

## Verification status

- Source scan: no `sorry`, `admit`, custom axioms, `unsafe`, or `native_decide`
  outside the independent Challenge.
- Package synchronization: exact definitions and 22 target signatures.
- Independent computation: recorded in `checks/results.json`.
- Lean compilation, kernel replay, axiom dependency audit, Comparator, and
  NanoDa: not run, as permitted by the task's draft-proof requirement.
