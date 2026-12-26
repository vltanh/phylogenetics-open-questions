# Paper–Lean correspondence and explicit boundary

**All 42 Lean targets are kernel-checked.**

## Statements and models

`Generated ray x` means that `x` is the sum of a finite list of actual rays. `CanonicalTranslate ray base x` is an explicit translate of that semigroup. The source paper's normal-toric theorem identifies this set with interior lattice points. The new degree-six/seven reduction is proved by the length of the generating list.

`LeafTree n` is an actual tree built by successively attaching a leaf, with `n` edges and `n+1` vertices. Every finite tree has such a presentation by leaf removal. `treeIncidence` is its explicit incidence map; `treeSolve` is the leaf-elimination inverse on zero-sum loads. The code proves injectivity and exact image without assuming an incidence-rank theorem.

`BoundarySolutions` is the subtype of actual edge/free-port assignments satisfying every vertex equation. `boundaryEquiv` constructs the bijection with free-port assignments of prescribed total parity. The forest theorem counts the dependent product of these actual solution spaces. Leafless compatibility follows from the arity and special-port counts, not from an assumed solution count.

`Bigrading` is used on the generated positive semigroup, not its entire ambient lattice. `GeneratedByOne` is an explicit additive generation property of a shifted compatible fiber; it is not a definition of Gorensteinness. The formal proof establishes nonprincipality from two distinct minimum-degree points. Normal-semigroup duality and Hilbert reciprocity provide the cited ring-theoretic interpretation.

## Mapping

| Paper | Lean | Exact correspondence |
| --- | --- | --- |
| Lemma 3.1, degree reduction | `degree_ray_sum`, `generated_degree_zero`, `generated_degree_one`, `canonical_at_six`, `canonical_at_seven` | Arbitrary monoid and any number of rays; unit degree forces list length zero or one. |
| Lemma 3.1, port conditions | `translated_ray_injective`, `port_rule_iff`, `canonical_port_match_iff`, `mismatched_port_obstruction` | No collisions after translation; exact `(3,3)`/`(2,4)` matching cases. |
| Lemma 3.2 | `treeIncidence_injective`, `treeIncidence_solve`, `treeIncidence_image_iff`, `boundary_card_of_pos`, `boundary_card_zero` | Actual arbitrary finite trees and all assignments, over arbitrary additive groups until the binary counting step. |
| Lemma 3.3 | `leafless_balanced_boundary_even`, `sum_fixedBoundaryBias`, `leafless_fixed_bias_zero`, `leafless_boundary_card` | Actual prescribed fixed endpoint bits, from the port-count identities. |
| Lemma 3.4 | `forest_boundary_card` with the degree-one/port equivalences | The component count is derived, including components with no free leaves. Turning a labelled ported block tree into these components is the explicit paper graph construction. |
| Theorem 1.1, principal translate | `matched_shift_principal` | Exact compatible additive translate when the canonical bidegrees match. Iteration over the block tree is the paper construction. |
| Theorem 1.1, mismatch obstruction | `mismatch_lower`, `mismatch_minimum_iff`, `two_minima_not_principal`, `mismatch_not_principal` | Positive grading and actual residual degrees; no assumed Gorenstein conclusion. |
| Bounds and minimum example | `block_tree_leaf_count`, `mismatch_exponent_at_least_five`, `smallest_counterexample_leaves`, `seven_leaf_count`, `eight_leaf_count` | Natural-number identities and inequalities for unrestricted block counts. |
| Section 4 coefficient check | `glued_numerator_not_symmetric` | Only the asymmetry of the displayed polynomial. Actual-ring Hilbert identification is independently computed, not claimed as Lean-proved. |

## External mathematical inputs

The following established facts are cited and used in the manuscript, not formalized or inserted as custom axioms:

1. The source's normal toric degenerations of the small sunlet rings, their injectively labelled degree-one rays and canonical points.
2. Their multigraded fiber-product interpretation and preservation of Hilbert functions, normality and Cohen–Macaulayness.
3. The canonical module description by interior lattice points of a normal affine semigroup.
4. Canonical Hilbert reciprocity and the Cohen–Macaulay-domain Gorenstein Hilbert criterion.
5. Routine translation between a ported finite block tree and its finite component presentations. The paper supplies the graph construction and rooting argument; the Lean proof starts with those explicit component trees and port counts.

The geometric conclusion is a complete mathematical claim with a formalized elementary proof core. The package does not claim a fully kernel-checked formalization of phylogenetic varieties or commutative-algebra duality. The manuscript says so explicitly. No assumptions asserting the new classification or its new counting formula are used in the formal targets.

## Independent Challenge/Solution

Both files import only Mathlib. Their definitions and theorem signatures are generated from the same proof sources and checked byte-for-byte after namespace renaming. The Solution contains the entire proof development, including the constructive equivalences; it never imports the Challenge. The Challenge has 42 deliberate theorem holes and no holes in definitions. The supplied library and Solution have no proof holes.

The build and both axiom audits passed under Lean `v4.37.0-rc1` at Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The library and standalone Solution targets depend only on `propext`, `Quot.sound`, and `Classical.choice`. Local Comparator accepted all 42 targets with the default Lean kernel and NanoDa disabled.
