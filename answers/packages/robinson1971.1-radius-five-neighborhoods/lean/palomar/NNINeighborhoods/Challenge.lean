import NNINeighborhoods.Defs
import NNINeighborhoods.CoreDefs
import NNINeighborhoods.ScaffoldDefs
import NNINeighborhoods.Core3Data
import NNINeighborhoods.Core4Data
import NNINeighborhoods.Core5Data
import NNINeighborhoods.Core6Data
import NNINeighborhoods.Core7Data
import NNINeighborhoods.Core8Data

open NNINeighborhoods Polynomial
namespace NNINeighborhoodsChallenge
variable {E : Type*} [DecidableEq E]
variable {V : Type*} {R : V → V → Prop} {origin : V} {label : V → ℕ}

theorem split_excursion_identity (A B X : Finset E) :
    (A \ X).card + (X \ B).card =
      (A \ B).card + ((A ∩ B) \ X).card + (X \ (A ∪ B)).card := by
  sorry

theorem outside_split_of_missing_common (C : E → E → Prop) (A B X : Finset E)
    (hA : Coherent C A) (hB : Coherent C B) (hX : Complete C X)
    (hmissing : ¬ A ∩ B ⊆ X) :
    ∃ c ∈ (A ∩ B) \ X, ∃ x ∈ X \ (A ∪ B), ¬ C c x := by
  sorry

theorem common_split_excursion_cost (C : E → E → Prop) (A B X : Finset E)
    (hA : Coherent C A) (hB : Coherent C B) (hX : Complete C X)
    (hmissing : ¬ A ∩ B ⊆ X) :
    (A \ B).card + 2 ≤ (A \ X).card + (X \ B).card := by
  sorry

theorem sdiff_triangle (A B X : Finset E) :
    (A \ B).card ≤ (A \ X).card + (X \ B).card := by
  sorry

theorem walk_split_budget (f : V → Finset E)
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    {k : ℕ} {a b : V} (w : WalkN R k a b) : (f a \ f b).card ≤ k := by
  sorry

theorem walk_fixed_or_excursion (P : V → Prop) {k : ℕ} {a b : V} (w : WalkN R k a b) :
    (P a ∧ P b ∧ WalkN (fun u v => R u v ∧ P u ∧ P v) k a b) ∨
      ∃ i j x, i + j = k ∧ WalkN R i a x ∧ WalkN R j x b ∧ ¬ P x := by
  sorry

theorem radius_five_preserving
    (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    {k : ℕ} {a b : V} (w : WalkN R k a b) (hk : k ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ∃ q, q ≤ k ∧ WalkN (FixedStep R f (f a ∩ f b)) q a b := by
  sorry

theorem certificate_lower_bound (h : DistanceCertificate R origin label)
    {k : ℕ} {v w : V} (path : WalkN R k v w) : label v ≤ k + label w := by
  sorry

theorem certificate_constructs_walk (h : DistanceCertificate R origin label) (v : V) :
    WalkN R (label v) v origin := by
  sorry

theorem certificate_exact_distance (h : DistanceCertificate R origin label) (v : V) :
    WalkN R (label v) v origin ∧
      ∀ k, WalkN R k v origin → label v ≤ k := by
  sorry

theorem walk_append {a b c : V} {p q : ℕ}
    (left : WalkN R p a b) (right : WalkN R q b c) : WalkN R (p + q) a c := by
  sorry

theorem sum_component_bounds (sizes costs : List ℕ)
    (hlen : sizes.length = costs.length)
    (hpositive : ∀ s ∈ sizes, 1 ≤ s)
    (hbound : ∀ i : Fin sizes.length, costs[i.val]'(by omega) ≤ 2 * sizes[i] - 1) :
    costs.sum + sizes.length ≤ 2 * sizes.sum := by
  sorry

theorem rows_give_distance_certificate (g : FiniteGraphData) (h : RowConditions g) :
    DistanceCertificate (graphStep g) ⟨g.source, h.1⟩ (graphLevel g) := by
  sorry

theorem cost_polynomial_append (xs ys : List ℕ) :
    costPolynomial (xs ++ ys) = costPolynomial xs + costPolynomial ys := by
  sorry

theorem cost_polynomial_shift (a : ℕ) (xs : List ℕ) :
    costPolynomial (xs.map (fun x => a + x)) = X ^ a * costPolynomial xs := by
  sorry

theorem cost_polynomial_product (xs ys : List ℕ) :
    costPolynomial (pairCosts xs ys) = costPolynomial xs * costPolynomial ys := by
  sorry

theorem component_cost_polynomial (components : List (List ℕ)) :
    costPolynomial (componentCosts components) =
      (components.map costPolynomial).prod := by
  sorry

theorem scaffold_fiber_enumeration (fibers : List (List (List ℕ))) :
    costPolynomial (fibers.flatMap componentCosts) =
      (fibers.map (fun components => (components.map costPolynomial).prod)).sum := by
  sorry

theorem port_polynomial_four : portPolynomial 4 = 6 * X := by
  sorry

theorem port_polynomial_five : portPolynomial 5 = 120 * X ^ 2 + 30 * X ^ 3 := by
  sorry

theorem port_polynomial_six : portPolynomial 6 =
    3600 * X ^ 3 + 3720 * X ^ 4 + 360 * X ^ 5 := by
  sorry

theorem port_polynomial_seven : portPolynomial 7 =
    141120 * X ^ 4 + 297360 * X ^ 5 := by
  sorry

theorem port_polynomial_eight : portPolynomial 8 = 6793920 * X ^ 5 := by
  sorry

theorem consumed_excess_identity (p : DegreeProfile) :
    consumed p = excess p + ∑ i, p i := by
  sorry

theorem scaffold_vertex_identity (n : ℕ) (p : DegreeProfile)
    (hvalid : consumed p ≤ n - 2) : internalVertices n p + excess p = n - 2 := by
  sorry

theorem profiles_five_complete (p : DegreeProfile) :
    p ∈ profilesFive ↔ excess p ≤ 5 := by
  sorry

theorem profiles_five_count : profilesFive.card = 19 := by
  sorry

theorem fixed_walk_forget (f : V → Finset E) (shared : Finset E)
    {k : ℕ} {a b : V} (w : WalkN (FixedStep R f shared) k a b) : WalkN R k a b := by
  sorry

theorem radius_five_ball_transport (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a b : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ReachWithin R r a b ↔ ReachWithin (FixedStep R f (f a ∩ f b)) r a b := by
  sorry

theorem radius_five_sphere_transport (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a b : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ExactSphere R r a b ↔ ExactSphere (FixedStep R f (f a ∩ f b)) r a b := by
  sorry

theorem radius_five_sphere_sets [Fintype V] (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : ∀ b, (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    sphereSet R r a = scaffoldSphereSet R f r a := by
  sorry

theorem universe3_insertion : trees3.toList = insertionTrees 3 := by
  sorry

theorem universe3_count : trees3.size = 1 := by
  sorry

theorem universe3_nodup : trees3.toList.Nodup := by
  sorry

theorem core0_rows_exact : RowsExact 3 trees3 coreData0 := by
  sorry

theorem core0_certificate : RowConditions coreData0 := by
  sorry

theorem core0_full_change : fullChangeSix trees3 coreData0 =
    [1, 0, 0, 0, 0, 0] := by
  sorry

theorem core0_shape_multiplicity : shapeMultiplicity 3 0 trees3 =
    1 := by
  sorry

theorem core0_source_shape :
    coreShape 3 (trees3.getD coreData0.source []) = 0 := by
  sorry

theorem core0_diameter_bound :
    ∀ v : Fin coreData0.rows.size, graphLevel coreData0 v ≤ 0 := by
  sorry

theorem universe4_insertion : trees4.toList = insertionTrees 4 := by
  sorry

theorem universe4_count : trees4.size = 3 := by
  sorry

theorem universe4_nodup : trees4.toList.Nodup := by
  sorry

theorem core1_rows_exact : RowsExact 4 trees4 coreData1 := by
  sorry

theorem core1_certificate : RowConditions coreData1 := by
  sorry

theorem core1_full_change : fullChangeSix trees4 coreData1 =
    [0, 2, 0, 0, 0, 0] := by
  sorry

theorem core1_shape_multiplicity : shapeMultiplicity 4 1 trees4 =
    3 := by
  sorry

theorem core1_source_shape :
    coreShape 4 (trees4.getD coreData1.source []) = 1 := by
  sorry

theorem core1_diameter_bound :
    ∀ v : Fin coreData1.rows.size, graphLevel coreData1 v ≤ 1 := by
  sorry

theorem universe5_insertion : trees5.toList = insertionTrees 5 := by
  sorry

theorem universe5_count : trees5.size = 15 := by
  sorry

theorem universe5_nodup : trees5.toList.Nodup := by
  sorry

theorem core2_rows_exact : RowsExact 5 trees5 coreData2 := by
  sorry

theorem core2_certificate : RowConditions coreData2 := by
  sorry

theorem core2_full_change : fullChangeSix trees5 coreData2 =
    [0, 0, 8, 2, 0, 0] := by
  sorry

theorem core2_shape_multiplicity : shapeMultiplicity 5 2 trees5 =
    15 := by
  sorry

theorem core2_source_shape :
    coreShape 5 (trees5.getD coreData2.source []) = 2 := by
  sorry

theorem core2_diameter_bound :
    ∀ v : Fin coreData2.rows.size, graphLevel coreData2 v ≤ 3 := by
  sorry

theorem universe6_insertion : trees6.toList = insertionTrees 6 := by
  sorry

theorem universe6_count : trees6.size = 105 := by
  sorry

theorem universe6_nodup : trees6.toList.Nodup := by
  sorry

theorem core3_rows_exact : RowsExact 6 trees6 coreData3 := by
  sorry

theorem core3_certificate : RowConditions coreData3 := by
  sorry

theorem core3_full_change : fullChangeSix trees6 coreData3 =
    [0, 0, 0, 36, 34, 4] := by
  sorry

theorem core3_shape_multiplicity : shapeMultiplicity 6 3 trees6 =
    90 := by
  sorry

theorem core3_source_shape :
    coreShape 6 (trees6.getD coreData3.source []) = 3 := by
  sorry

theorem core3_diameter_bound :
    ∀ v : Fin coreData3.rows.size, graphLevel coreData3 v ≤ 5 := by
  sorry

theorem core4_rows_exact : RowsExact 6 trees6 coreData4 := by
  sorry

theorem core4_certificate : RowConditions coreData4 := by
  sorry

theorem core4_full_change : fullChangeSix trees6 coreData4 =
    [0, 0, 0, 24, 44, 0] := by
  sorry

theorem core4_shape_multiplicity : shapeMultiplicity 6 4 trees6 =
    15 := by
  sorry

theorem core4_source_shape :
    coreShape 6 (trees6.getD coreData4.source []) = 4 := by
  sorry

theorem core4_diameter_bound :
    ∀ v : Fin coreData4.rows.size, graphLevel coreData4 v ≤ 4 := by
  sorry

theorem universe7_insertion : trees7.toList = insertionTrees 7 := by
  sorry

theorem universe7_count : trees7.size = 945 := by
  sorry

theorem universe7_nodup : trees7.toList.Nodup := by
  sorry

theorem core5_rows_exact : RowsExact 7 trees7 coreData5 := by
  sorry

theorem core5_certificate : RowConditions coreData5 := by
  sorry

theorem core5_full_change : fullChangeSix trees7 coreData5 =
    [0, 0, 0, 0, 168, 320] := by
  sorry

theorem core5_shape_multiplicity : shapeMultiplicity 7 5 trees7 =
    630 := by
  sorry

theorem core5_source_shape :
    coreShape 7 (trees7.getD coreData5.source []) = 5 := by
  sorry

theorem core6_rows_exact : RowsExact 7 trees7 coreData6 := by
  sorry

theorem core6_certificate : RowConditions coreData6 := by
  sorry

theorem core6_full_change : fullChangeSix trees7 coreData6 =
    [0, 0, 0, 0, 112, 304] := by
  sorry

theorem core6_shape_multiplicity : shapeMultiplicity 7 6 trees7 =
    315 := by
  sorry

theorem core6_source_shape :
    coreShape 7 (trees7.getD coreData6.source []) = 6 := by
  sorry

theorem universe8_insertion : trees8.toList = insertionTrees 8 := by
  sorry

theorem universe8_count : trees8.size = 10395 := by
  sorry

theorem universe8_nodup : trees8.toList.Nodup := by
  sorry

theorem core7_rows_exact : RowsExact 8 trees8 coreData7 := by
  sorry

theorem core7_certificate : RowConditions coreData7 := by
  sorry

theorem core7_full_change : fullChangeSix trees8 coreData7 =
    [0, 0, 0, 0, 0, 796] := by
  sorry

theorem core7_shape_multiplicity : shapeMultiplicity 8 7 trees8 =
    5040 := by
  sorry

theorem core7_source_shape :
    coreShape 8 (trees8.getD coreData7.source []) = 7 := by
  sorry

theorem core8_rows_exact : RowsExact 8 trees8 coreData8 := by
  sorry

theorem core8_certificate : RowConditions coreData8 := by
  sorry

theorem core8_full_change : fullChangeSix trees8 coreData8 =
    [0, 0, 0, 0, 0, 528] := by
  sorry

theorem core8_shape_multiplicity : shapeMultiplicity 8 8 trees8 =
    2520 := by
  sorry

theorem core8_source_shape :
    coreShape 8 (trees8.getD coreData8.source []) = 8 := by
  sorry

theorem core9_rows_exact : RowsExact 8 trees8 coreData9 := by
  sorry

theorem core9_certificate : RowConditions coreData9 := by
  sorry

theorem core9_full_change : fullChangeSix trees8 coreData9 =
    [0, 0, 0, 0, 0, 528] := by
  sorry

theorem core9_shape_multiplicity : shapeMultiplicity 8 9 trees8 =
    2520 := by
  sorry

theorem core9_source_shape :
    coreShape 8 (trees8.getD coreData9.source []) = 9 := by
  sorry

theorem core10_rows_exact : RowsExact 8 trees8 coreData10 := by
  sorry

theorem core10_certificate : RowConditions coreData10 := by
  sorry

theorem core10_full_change : fullChangeSix trees8 coreData10 =
    [0, 0, 0, 0, 0, 384] := by
  sorry

theorem core10_shape_multiplicity : shapeMultiplicity 8 10 trees8 =
    315 := by
  sorry

theorem core10_source_shape :
    coreShape 8 (trees8.getD coreData10.source []) = 10 := by
  sorry

end NNINeighborhoodsChallenge
