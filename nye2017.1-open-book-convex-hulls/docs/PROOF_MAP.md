# Paper-to-Lean correspondence

**Partial; source-reviewed, uncompiled.** All declarations below have proof bodies in `lean/OpenBookHull/` and in the independent `OpenBookHullChallenge` Solution replay. Their Challenge signatures are copied literally by `lean/scripts/sync_palomar.py`. Each target is an actual hull, affine-span, dimension, compactness, or certificate statement; the targets do not assume the conclusions as abstract oracle properties.

| Paper statement | Lean declarations | Content encoded |
| --- | --- | --- |
| Theorem 1, exact hull | `bookHull_eq_pageHull`, `bookHull_polytope` | Equality between the intersection-defined book hull and the explicitly generated ordinary convex hull in each page |
| Theorem 1, common spine face | `spine_slice_iff` | The zero-height slice is exactly the convex hull of the spine generators |
| Theorem 1, finite data | `data_nonnegative`, `data_spineSeeds_finite`, `data_pageSeeds_finite`, `finite_data_compact`, `finite_data_closed` | Finite indexed input explicitly produces finite generator sets and compact, closed page fibres |
| Lemma 2 | `cross_mix` | Nonnegative crossing-mixture coefficients, sum one, and exact crossing identity |
| Theorem 3, spine affine span | `recover_projection`, `spine_affineSpan_eq` | Three positive-radius crossings recover every input projection in affine span; equality with all input projections follows |
| Theorem 3, occupied pages | `page_affineSpan_iff`, `page_affineSpan_product`, `page_dimension_eq` | Full cylindrical affine span and the exact `finrank + 1` dimension identity |
| Theorem 3, unoccupied pages | `unoccupied_page_eq` | A page without positive-height input is exactly the lifted spine hull |
| Lemma 4 | `projection_certificate_sound` | Feasibility plus vertex support inequalities certifies minimization over the entire polytope |
| Corollary 5 | `global_certificate_sound` | Certificates for nonempty pages and least page objective certify a global book-hull minimizer; empty pages are omitted explicitly |

## Definitions and proof routes

`Defs.lean` defines the coordinate charts, finite binary convex closure `Hull`, crossings, generator sets, a convex family of pages, the hull as an intersection, finite input arrays, the three-page hypothesis, squared distance, and certificates. `Hull.lean` proves that the binary closure equals Mathlib's `convexHull`, proves the mixture identity and common spine slice, proves closure and minimality, and derives finiteness from indexed observations. `Affine.lean` proves the recovery identity and affine saturation, including the numerical dimension formula. `Projection.lean` proves the quadratic identity and certificate soundness.

Challenge imports **only Mathlib**, defines its own copies of all problem data, and states 17 targets with deliberate `sorry` placeholders. Solution also imports **only Mathlib** and replays all definitions and all proof bodies under the Challenge namespace. It does not import Challenge or the project library. Thus independent elaboration environments do not obtain target proofs by importing a solved project.

The metadata and Comparator list exactly the same 17 targets. The axiom-audit script traverses the project library and standalone Solution, excludes Challenge, and rejects axioms outside `propext`, `Quot.sound`, and `Classical.choice` when run in a future Lean validation.

## Exact formal boundary

The formal model uses the three coordinate closure rules: ordinary convexity within each page, shared spine representations, and cross-page crossings. The manuscript derives their equivalence to geodesic convexity by unfolding two pages. The Lean development does not define the quotient metric space or prove the geodesic formula there. The whole-book compactness conclusion follows in the paper from the finite union of compact page images; Lean proves compactness and closedness for each page separately.

The common-split BHV product embedding uses the standard geodesic decomposition and is a stated mathematical interface, not a Lean graph formalization. The two-page unfolding, sharp finite-sample bound and examples, standard rank calculation for affine simplices, existence/completeness of active-set enumeration via ordinary finite-dimensional convexity, operation counts, and refinement of the Python solver are explained paper consequences rather than additional formal targets. In particular, the exact occupied-page dimension identity itself **is** a formal target.

The paper's main numbered results are represented through the above coordinate interface. No additional conditional hypothesis assumes the hull formula, affine saturation, or certificate soundness. No unrestricted BHV theorem is asserted.

## Validation meaning

Textual absence of proof holes and exact source synchronization are checked. Algebra, ranks and numerical certificates are independently checked over Python `Fraction`. Mathlib API names were compared with source at the pinned commit. These activities do not establish Lean elaboration or kernel acceptance. No Lean compiler, Comparator, NanoDa, or axiom-audit execution has been performed; no human has reviewed the proofs line by line.
