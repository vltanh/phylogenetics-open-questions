import NNINeighborhoods.Main

open NNINeighborhoods Polynomial
namespace NNINeighborhoodsChallenge
variable {E : Type*} [DecidableEq E]
variable {V : Type*} {R : V → V → Prop} {origin : V} {label : V → ℕ}

theorem split_excursion_identity (A B X : Finset E) :
    (A \ X).card + (X \ B).card =
      (A \ B).card + ((A ∩ B) \ X).card + (X \ (A ∪ B)).card := by
  apply NNINeighborhoods.split_excursion_identity <;> assumption

theorem outside_split_of_missing_common (C : E → E → Prop) (A B X : Finset E)
    (hA : Coherent C A) (hB : Coherent C B) (hX : Complete C X)
    (hmissing : ¬ A ∩ B ⊆ X) :
    ∃ c ∈ (A ∩ B) \ X, ∃ x ∈ X \ (A ∪ B), ¬ C c x := by
  apply NNINeighborhoods.outside_split_of_missing_common <;> assumption

theorem common_split_excursion_cost (C : E → E → Prop) (A B X : Finset E)
    (hA : Coherent C A) (hB : Coherent C B) (hX : Complete C X)
    (hmissing : ¬ A ∩ B ⊆ X) :
    (A \ B).card + 2 ≤ (A \ X).card + (X \ B).card := by
  apply NNINeighborhoods.common_split_excursion_cost <;> assumption

theorem sdiff_triangle (A B X : Finset E) :
    (A \ B).card ≤ (A \ X).card + (X \ B).card := by
  apply NNINeighborhoods.sdiff_triangle <;> assumption

theorem walk_split_budget (f : V → Finset E)
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    {k : ℕ} {a b : V} (w : WalkN R k a b) : (f a \ f b).card ≤ k := by
  apply NNINeighborhoods.walk_split_budget <;> assumption

theorem walk_fixed_or_excursion (P : V → Prop) {k : ℕ} {a b : V} (w : WalkN R k a b) :
    (P a ∧ P b ∧ WalkN (fun u v => R u v ∧ P u ∧ P v) k a b) ∨
      ∃ i j x, i + j = k ∧ WalkN R i a x ∧ WalkN R j x b ∧ ¬ P x := by
  apply NNINeighborhoods.walk_fixed_or_excursion <;> assumption

theorem radius_five_preserving
    (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    {k : ℕ} {a b : V} (w : WalkN R k a b) (hk : k ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ∃ q, q ≤ k ∧ WalkN (FixedStep R f (f a ∩ f b)) q a b := by
  apply NNINeighborhoods.radius_five_preserving <;> assumption

theorem certificate_lower_bound (h : DistanceCertificate R origin label)
    {k : ℕ} {v w : V} (path : WalkN R k v w) : label v ≤ k + label w := by
  apply NNINeighborhoods.certificate_lower_bound <;> assumption

theorem certificate_constructs_walk (h : DistanceCertificate R origin label) (v : V) :
    WalkN R (label v) v origin := by
  apply NNINeighborhoods.certificate_constructs_walk <;> assumption

theorem certificate_exact_distance (h : DistanceCertificate R origin label) (v : V) :
    WalkN R (label v) v origin ∧
      ∀ k, WalkN R k v origin → label v ≤ k := by
  apply NNINeighborhoods.certificate_exact_distance <;> assumption

theorem walk_append {a b c : V} {p q : ℕ}
    (left : WalkN R p a b) (right : WalkN R q b c) : WalkN R (p + q) a c := by
  apply NNINeighborhoods.walk_append <;> assumption

theorem sum_component_bounds (sizes costs : List ℕ)
    (hlen : sizes.length = costs.length)
    (hpositive : ∀ s ∈ sizes, 1 ≤ s)
    (hbound : ∀ i : Fin sizes.length, costs[i.val]'(by omega) ≤ 2 * sizes[i] - 1) :
    costs.sum + sizes.length ≤ 2 * sizes.sum := by
  apply NNINeighborhoods.sum_component_bounds <;> assumption

theorem rows_give_distance_certificate (g : FiniteGraphData) (h : RowConditions g) :
    DistanceCertificate (graphStep g) ⟨g.source, h.1⟩ (graphLevel g) := by
  apply NNINeighborhoods.rows_give_distance_certificate <;> assumption

theorem cost_polynomial_append (xs ys : List ℕ) :
    costPolynomial (xs ++ ys) = costPolynomial xs + costPolynomial ys := by
  apply NNINeighborhoods.cost_polynomial_append <;> assumption

theorem cost_polynomial_shift (a : ℕ) (xs : List ℕ) :
    costPolynomial (xs.map (fun x => a + x)) = X ^ a * costPolynomial xs := by
  apply NNINeighborhoods.cost_polynomial_shift <;> assumption

theorem cost_polynomial_product (xs ys : List ℕ) :
    costPolynomial (pairCosts xs ys) = costPolynomial xs * costPolynomial ys := by
  apply NNINeighborhoods.cost_polynomial_product <;> assumption

theorem component_cost_polynomial (components : List (List ℕ)) :
    costPolynomial (componentCosts components) =
      (components.map costPolynomial).prod := by
  apply NNINeighborhoods.component_cost_polynomial <;> assumption

theorem scaffold_fiber_enumeration (fibers : List (List (List ℕ))) :
    costPolynomial (fibers.flatMap componentCosts) =
      (fibers.map (fun components => (components.map costPolynomial).prod)).sum := by
  apply NNINeighborhoods.scaffold_fiber_enumeration <;> assumption

theorem port_polynomial_four : portPolynomial 4 = 6 * X := by
  apply NNINeighborhoods.port_polynomial_four <;> assumption

theorem port_polynomial_five : portPolynomial 5 = 120 * X ^ 2 + 30 * X ^ 3 := by
  apply NNINeighborhoods.port_polynomial_five <;> assumption

theorem port_polynomial_six : portPolynomial 6 =
    3600 * X ^ 3 + 3720 * X ^ 4 + 360 * X ^ 5 := by
  apply NNINeighborhoods.port_polynomial_six <;> assumption

theorem port_polynomial_seven : portPolynomial 7 =
    141120 * X ^ 4 + 297360 * X ^ 5 := by
  apply NNINeighborhoods.port_polynomial_seven <;> assumption

theorem port_polynomial_eight : portPolynomial 8 = 6793920 * X ^ 5 := by
  apply NNINeighborhoods.port_polynomial_eight <;> assumption

theorem consumed_excess_identity (p : DegreeProfile) :
    consumed p = excess p + ∑ i, p i := by
  apply NNINeighborhoods.consumed_excess_identity <;> assumption

theorem scaffold_vertex_identity (n : ℕ) (p : DegreeProfile)
    (hvalid : consumed p ≤ n - 2) : internalVertices n p + excess p = n - 2 := by
  apply NNINeighborhoods.scaffold_vertex_identity <;> assumption

theorem profiles_five_complete (p : DegreeProfile) :
    p ∈ profilesFive ↔ excess p ≤ 5 := by
  apply NNINeighborhoods.profiles_five_complete <;> assumption

theorem profiles_five_count : profilesFive.card = 19 := by
  apply NNINeighborhoods.profiles_five_count <;> assumption

theorem fixed_walk_forget (f : V → Finset E) (shared : Finset E)
    {k : ℕ} {a b : V} (w : WalkN (FixedStep R f shared) k a b) : WalkN R k a b := by
  apply NNINeighborhoods.fixed_walk_forget <;> assumption

theorem radius_five_ball_transport (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a b : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ReachWithin R r a b ↔ ReachWithin (FixedStep R f (f a ∩ f b)) r a b := by
  apply NNINeighborhoods.radius_five_ball_transport <;> assumption

theorem radius_five_sphere_transport (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a b : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    ExactSphere R r a b ↔ ExactSphere (FixedStep R f (f a ∩ f b)) r a b := by
  apply NNINeighborhoods.radius_five_sphere_transport <;> assumption

theorem radius_five_sphere_sets [Fintype V] (f : V → Finset E) (C : E → E → Prop)
    (hcoherent : ∀ v, Coherent C (f v)) (hcomplete : ∀ v, Complete C (f v))
    (hstep : ∀ u v, R u v → (f u \ f v).card ≤ 1)
    (a : V) (r : ℕ) (hr : r ≤ 5)
    (hsmall : ∀ b, (f a \ f b).card ≤ 3 →
      ∃ q, q ≤ 2 * (f a \ f b).card - 1 ∧
        WalkN (FixedStep R f (f a ∩ f b)) q a b) :
    sphereSet R r a = scaffoldSphereSet R f r a := by
  apply NNINeighborhoods.radius_five_sphere_sets <;> assumption

theorem universe3_insertion : trees3.toList = insertionTrees 3 := by
  apply NNINeighborhoods.universe3_insertion <;> assumption

theorem universe3_count : trees3.size = 1 := by
  apply NNINeighborhoods.universe3_count <;> assumption

theorem universe3_nodup : trees3.toList.Nodup := by
  apply NNINeighborhoods.universe3_nodup <;> assumption

theorem core0_rows_exact : RowsExact 3 trees3 coreData0 := by
  apply NNINeighborhoods.core0_rows_exact <;> assumption

theorem core0_certificate : RowConditions coreData0 := by
  apply NNINeighborhoods.core0_certificate <;> assumption

theorem core0_full_change : fullChangeSix trees3 coreData0 =
    [1, 0, 0, 0, 0, 0] := by
  apply NNINeighborhoods.core0_full_change <;> assumption

theorem core0_shape_multiplicity : shapeMultiplicity 3 0 trees3 =
    1 := by
  apply NNINeighborhoods.core0_shape_multiplicity <;> assumption

theorem core0_source_shape :
    coreShape 3 (trees3.getD coreData0.source []) = 0 := by
  apply NNINeighborhoods.core0_source_shape <;> assumption

theorem core0_diameter_bound :
    ∀ v : Fin coreData0.rows.size, graphLevel coreData0 v ≤ 0 := by
  apply NNINeighborhoods.core0_diameter_bound <;> assumption

theorem universe4_insertion : trees4.toList = insertionTrees 4 := by
  apply NNINeighborhoods.universe4_insertion <;> assumption

theorem universe4_count : trees4.size = 3 := by
  apply NNINeighborhoods.universe4_count <;> assumption

theorem universe4_nodup : trees4.toList.Nodup := by
  apply NNINeighborhoods.universe4_nodup <;> assumption

theorem core1_rows_exact : RowsExact 4 trees4 coreData1 := by
  apply NNINeighborhoods.core1_rows_exact <;> assumption

theorem core1_certificate : RowConditions coreData1 := by
  apply NNINeighborhoods.core1_certificate <;> assumption

theorem core1_full_change : fullChangeSix trees4 coreData1 =
    [0, 2, 0, 0, 0, 0] := by
  apply NNINeighborhoods.core1_full_change <;> assumption

theorem core1_shape_multiplicity : shapeMultiplicity 4 1 trees4 =
    3 := by
  apply NNINeighborhoods.core1_shape_multiplicity <;> assumption

theorem core1_source_shape :
    coreShape 4 (trees4.getD coreData1.source []) = 1 := by
  apply NNINeighborhoods.core1_source_shape <;> assumption

theorem core1_diameter_bound :
    ∀ v : Fin coreData1.rows.size, graphLevel coreData1 v ≤ 1 := by
  apply NNINeighborhoods.core1_diameter_bound <;> assumption

theorem universe5_insertion : trees5.toList = insertionTrees 5 := by
  apply NNINeighborhoods.universe5_insertion <;> assumption

theorem universe5_count : trees5.size = 15 := by
  apply NNINeighborhoods.universe5_count <;> assumption

theorem universe5_nodup : trees5.toList.Nodup := by
  apply NNINeighborhoods.universe5_nodup <;> assumption

theorem core2_rows_exact : RowsExact 5 trees5 coreData2 := by
  apply NNINeighborhoods.core2_rows_exact <;> assumption

theorem core2_certificate : RowConditions coreData2 := by
  apply NNINeighborhoods.core2_certificate <;> assumption

theorem core2_full_change : fullChangeSix trees5 coreData2 =
    [0, 0, 8, 2, 0, 0] := by
  apply NNINeighborhoods.core2_full_change <;> assumption

theorem core2_shape_multiplicity : shapeMultiplicity 5 2 trees5 =
    15 := by
  apply NNINeighborhoods.core2_shape_multiplicity <;> assumption

theorem core2_source_shape :
    coreShape 5 (trees5.getD coreData2.source []) = 2 := by
  apply NNINeighborhoods.core2_source_shape <;> assumption

theorem core2_diameter_bound :
    ∀ v : Fin coreData2.rows.size, graphLevel coreData2 v ≤ 3 := by
  apply NNINeighborhoods.core2_diameter_bound <;> assumption

theorem universe6_insertion : trees6.toList = insertionTrees 6 := by
  apply NNINeighborhoods.universe6_insertion <;> assumption

theorem universe6_count : trees6.size = 105 := by
  apply NNINeighborhoods.universe6_count <;> assumption

theorem universe6_nodup : trees6.toList.Nodup := by
  apply NNINeighborhoods.universe6_nodup <;> assumption

theorem core3_rows_exact : RowsExact 6 trees6 coreData3 := by
  apply NNINeighborhoods.core3_rows_exact <;> assumption

theorem core3_certificate : RowConditions coreData3 := by
  apply NNINeighborhoods.core3_certificate <;> assumption

theorem core3_full_change : fullChangeSix trees6 coreData3 =
    [0, 0, 0, 36, 34, 4] := by
  apply NNINeighborhoods.core3_full_change <;> assumption

theorem core3_shape_multiplicity : shapeMultiplicity 6 3 trees6 =
    90 := by
  apply NNINeighborhoods.core3_shape_multiplicity <;> assumption

theorem core3_source_shape :
    coreShape 6 (trees6.getD coreData3.source []) = 3 := by
  apply NNINeighborhoods.core3_source_shape <;> assumption

theorem core3_diameter_bound :
    ∀ v : Fin coreData3.rows.size, graphLevel coreData3 v ≤ 5 := by
  apply NNINeighborhoods.core3_diameter_bound <;> assumption

theorem core4_rows_exact : RowsExact 6 trees6 coreData4 := by
  apply NNINeighborhoods.core4_rows_exact <;> assumption

theorem core4_certificate : RowConditions coreData4 := by
  apply NNINeighborhoods.core4_certificate <;> assumption

theorem core4_full_change : fullChangeSix trees6 coreData4 =
    [0, 0, 0, 24, 44, 0] := by
  apply NNINeighborhoods.core4_full_change <;> assumption

theorem core4_shape_multiplicity : shapeMultiplicity 6 4 trees6 =
    15 := by
  apply NNINeighborhoods.core4_shape_multiplicity <;> assumption

theorem core4_source_shape :
    coreShape 6 (trees6.getD coreData4.source []) = 4 := by
  apply NNINeighborhoods.core4_source_shape <;> assumption

theorem core4_diameter_bound :
    ∀ v : Fin coreData4.rows.size, graphLevel coreData4 v ≤ 4 := by
  apply NNINeighborhoods.core4_diameter_bound <;> assumption

theorem universe7_insertion : trees7.toList = insertionTrees 7 := by
  apply NNINeighborhoods.universe7_insertion <;> assumption

theorem universe7_count : trees7.size = 945 := by
  apply NNINeighborhoods.universe7_count <;> assumption

theorem universe7_nodup : trees7.toList.Nodup := by
  apply NNINeighborhoods.universe7_nodup <;> assumption

theorem core5_rows_exact : RowsExact 7 trees7 coreData5 := by
  apply NNINeighborhoods.core5_rows_exact <;> assumption

theorem core5_certificate : RowConditions coreData5 := by
  apply NNINeighborhoods.core5_certificate <;> assumption

theorem core5_full_change : fullChangeSix trees7 coreData5 =
    [0, 0, 0, 0, 168, 320] := by
  apply NNINeighborhoods.core5_full_change <;> assumption

theorem core5_shape_multiplicity : shapeMultiplicity 7 5 trees7 =
    630 := by
  apply NNINeighborhoods.core5_shape_multiplicity <;> assumption

theorem core5_source_shape :
    coreShape 7 (trees7.getD coreData5.source []) = 5 := by
  apply NNINeighborhoods.core5_source_shape <;> assumption

theorem core6_rows_exact : RowsExact 7 trees7 coreData6 := by
  apply NNINeighborhoods.core6_rows_exact <;> assumption

theorem core6_certificate : RowConditions coreData6 := by
  apply NNINeighborhoods.core6_certificate <;> assumption

theorem core6_full_change : fullChangeSix trees7 coreData6 =
    [0, 0, 0, 0, 112, 304] := by
  apply NNINeighborhoods.core6_full_change <;> assumption

theorem core6_shape_multiplicity : shapeMultiplicity 7 6 trees7 =
    315 := by
  apply NNINeighborhoods.core6_shape_multiplicity <;> assumption

theorem core6_source_shape :
    coreShape 7 (trees7.getD coreData6.source []) = 6 := by
  apply NNINeighborhoods.core6_source_shape <;> assumption

theorem universe8_insertion : trees8.toList = insertionTrees 8 := by
  apply NNINeighborhoods.universe8_insertion <;> assumption

theorem universe8_count : trees8.size = 10395 := by
  apply NNINeighborhoods.universe8_count <;> assumption

theorem universe8_nodup : trees8.toList.Nodup := by
  apply NNINeighborhoods.universe8_nodup <;> assumption

theorem core7_rows_exact : RowsExact 8 trees8 coreData7 := by
  apply NNINeighborhoods.core7_rows_exact <;> assumption

theorem core7_certificate : RowConditions coreData7 := by
  apply NNINeighborhoods.core7_certificate <;> assumption

theorem core7_full_change : fullChangeSix trees8 coreData7 =
    [0, 0, 0, 0, 0, 796] := by
  apply NNINeighborhoods.core7_full_change <;> assumption

theorem core7_shape_multiplicity : shapeMultiplicity 8 7 trees8 =
    5040 := by
  apply NNINeighborhoods.core7_shape_multiplicity <;> assumption

theorem core7_source_shape :
    coreShape 8 (trees8.getD coreData7.source []) = 7 := by
  apply NNINeighborhoods.core7_source_shape <;> assumption

theorem core8_rows_exact : RowsExact 8 trees8 coreData8 := by
  apply NNINeighborhoods.core8_rows_exact <;> assumption

theorem core8_certificate : RowConditions coreData8 := by
  apply NNINeighborhoods.core8_certificate <;> assumption

theorem core8_full_change : fullChangeSix trees8 coreData8 =
    [0, 0, 0, 0, 0, 528] := by
  apply NNINeighborhoods.core8_full_change <;> assumption

theorem core8_shape_multiplicity : shapeMultiplicity 8 8 trees8 =
    2520 := by
  apply NNINeighborhoods.core8_shape_multiplicity <;> assumption

theorem core8_source_shape :
    coreShape 8 (trees8.getD coreData8.source []) = 8 := by
  apply NNINeighborhoods.core8_source_shape <;> assumption

theorem core9_rows_exact : RowsExact 8 trees8 coreData9 := by
  apply NNINeighborhoods.core9_rows_exact <;> assumption

theorem core9_certificate : RowConditions coreData9 := by
  apply NNINeighborhoods.core9_certificate <;> assumption

theorem core9_full_change : fullChangeSix trees8 coreData9 =
    [0, 0, 0, 0, 0, 528] := by
  apply NNINeighborhoods.core9_full_change <;> assumption

theorem core9_shape_multiplicity : shapeMultiplicity 8 9 trees8 =
    2520 := by
  apply NNINeighborhoods.core9_shape_multiplicity <;> assumption

theorem core9_source_shape :
    coreShape 8 (trees8.getD coreData9.source []) = 9 := by
  apply NNINeighborhoods.core9_source_shape <;> assumption

theorem core10_rows_exact : RowsExact 8 trees8 coreData10 := by
  apply NNINeighborhoods.core10_rows_exact <;> assumption

theorem core10_certificate : RowConditions coreData10 := by
  apply NNINeighborhoods.core10_certificate <;> assumption

theorem core10_full_change : fullChangeSix trees8 coreData10 =
    [0, 0, 0, 0, 0, 384] := by
  apply NNINeighborhoods.core10_full_change <;> assumption

theorem core10_shape_multiplicity : shapeMultiplicity 8 10 trees8 =
    315 := by
  apply NNINeighborhoods.core10_shape_multiplicity <;> assumption

theorem core10_source_shape :
    coreShape 8 (trees8.getD coreData10.source []) = 10 := by
  apply NNINeighborhoods.core10_source_shape <;> assumption

end NNINeighborhoodsChallenge
