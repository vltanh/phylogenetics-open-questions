import TripletDistance.Defs

namespace TripletDistance
open scoped BigOperators
variable {L I J : Type*} [DecidableEq L] [DecidableEq I] [DecidableEq J]

@[simp] theorem mass_empty (w : L → ℚ) : mass w ∅ = 0 := by simp [mass]
@[simp] theorem mass_singleton (w : L → ℚ) (a : L) : mass w {a} = w a := by
  simp [mass]
@[simp] theorem pair2_empty (w : L → ℚ) : pair2 w ∅ = 0 := by simp [pair2]
@[simp] theorem pair2_singleton (w : L → ℚ) (a : L) : pair2 w {a} = 0 := by
  simp [pair2]

theorem pair2_subset_singleton (w : L → ℚ) (s : Finset L) (a : L)
    (h : s ⊆ {a}) : pair2 w s = 0 := by
  rcases Finset.subset_singleton_iff.mp h with rfl | rfl <;> simp

@[simp] theorem pair2_inter_singleton (w : L → ℚ) (s : Finset L) (a : L) :
    pair2 w (s ∩ {a}) = 0 :=
  pair2_subset_singleton w _ a Finset.inter_subset_right

@[simp] theorem pair2_singleton_inter (w : L → ℚ) (a : L) (s : Finset L) :
    pair2 w ({a} ∩ s) = 0 :=
  pair2_subset_singleton w _ a Finset.inter_subset_left

theorem singleton_cross_zero (w : L → ℚ) (X Y : Finset L)
    (h : Disjoint X Y) (a : L) :
    mass w (X ∩ {a}) * mass w (Y ∩ {a}) = 0 := by
  by_cases hx : a ∈ X
  · have hy : a ∉ Y := fun hy => (Finset.disjoint_left.mp h) hx hy
    simp [Finset.inter_singleton, hx, hy]
  · simp [Finset.inter_singleton, hx]

theorem gamma2_sparse (w : L → ℚ) (C : I → Finset L) (K : ChildSet I L)
    (X Y : Finset L) (h : Disjoint X Y) :
    denseGamma2 w C K X Y = sparseGamma2 w C K X Y := by
  have hz (a : L) : mass w (X ∩ {a}) * mass w (Y ∩ {a}) *
      (mass w X - mass w (X ∩ {a})) = 0 := by
    rw [singleton_cross_zero w X Y h a, zero_mul]
  simp [denseGamma2, sparseGamma2, childSum, nodeCluster, hz]

theorem singleton_inter_factor_zero (w : L → ℚ) (a : L) (B : Finset L) :
    mass w ({a} ∩ B) * (mass w {a} - mass w ({a} ∩ B)) = 0 := by
  by_cases h : a ∈ B <;> simp [Finset.singleton_inter, h]

@[simp] theorem gamma2_singleton (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (a : L) (Y : Finset L) :
    denseGamma2 w C K {a} Y = 0 := by
  have hz (b : Sum I L) :
      mass w ({a} ∩ nodeCluster C b) * mass w (Y ∩ nodeCluster C b) *
      (mass w {a} - mass w ({a} ∩ nodeCluster C b)) = 0 := by
    calc
      _ = (mass w ({a} ∩ nodeCluster C b) *
          (mass w {a} - mass w ({a} ∩ nodeCluster C b))) *
          mass w (Y ∩ nodeCluster C b) := by ring
      _ = 0 := by rw [singleton_inter_factor_zero]; simp
  simp only [denseGamma2, childSum, pair2_singleton, pair2_singleton_inter, hz,
    Finset.sum_const_zero, add_zero, mul_zero, zero_mul, sub_zero]

@[simp] theorem gamma2_empty (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (Y : Finset L) : denseGamma2 w C K ∅ Y = 0 := by
  simp [denseGamma2, childSum]

theorem gamma2_subset_singleton (w : L → ℚ) (C : I → Finset L)
    (K : ChildSet I L) (X Y : Finset L) (a : L) (h : X ⊆ {a}) :
    denseGamma2 w C K X Y = 0 := by
  rcases Finset.subset_singleton_iff.mp h with rfl | rfl <;> simp

theorem pair2_sparse (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L) :
    densePair2 w C D K H U V = sparsePair2 w C D K H U V := by
  simp [densePair2, sparsePair2, childSum, nodeCluster]

theorem disjoint_inter_sdiff_of_subset (A U V : Finset L) (h : A ⊆ U) :
    Disjoint (A ∩ V) (V \ U) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (Finset.mem_sdiff.mp hy).2 (h (Finset.mem_inter.mp hx).1)

theorem mixed2_sparse (w : L → ℚ) (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L)
    (hsub : ∀ a ∈ K.internal, C a ⊆ U) :
    denseMixed2 w C D K H U V = sparseMixed2 w C D K H U V := by
  have hroot := disjoint_inter_sdiff_of_subset U U V (fun _ h => h)
  have hchild (a : I) (ha : a ∈ K.internal) :=
    disjoint_inter_sdiff_of_subset (C a) U V (hsub a ha)
  have hz (x : L) : denseGamma2 w D H ({x} ∩ V) (V \ U) = 0 :=
    gamma2_subset_singleton w D H _ _ x Finset.inter_subset_left
  unfold denseMixed2 sparseMixed2
  rw [gamma2_sparse w D H _ _ hroot]
  congr 1
  simp only [childSum, nodeCluster, hz, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  exact gamma2_sparse w D H _ _ (hchild a ha)

/-- The complete new evaluation transformation, before summing over vertex pairs. -/
theorem sparse_counting_transformation (w : L → ℚ)
    (C : I → Finset L) (D : J → Finset L)
    (K : ChildSet I L) (H : ChildSet J L) (U V : Finset L)
    (hC : ∀ a ∈ K.internal, C a ⊆ U)
    (hD : ∀ b ∈ H.internal, D b ⊆ V) :
    (densePair2 w C D K H U V,
      denseMixed2 w C D K H U V,
      denseMixed2 w D C H K V U) =
    (sparsePair2 w C D K H U V,
      sparseMixed2 w C D K H U V,
      sparseMixed2 w D C H K V U) := by
  rw [pair2_sparse, mixed2_sparse w C D K H U V hC,
    mixed2_sparse w D C H K V U hD]

end TripletDistance
