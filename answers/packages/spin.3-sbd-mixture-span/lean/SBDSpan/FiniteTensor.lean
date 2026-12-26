import SBDSpan.Defs

/-! Finite tensor expansion. All identities concern the actual coordinate arrays. -/
noncomputable section
open scoped BigOperators
namespace SBDSpan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem mass_productLaw (v : ι → κ → ℝ) :
    mass (productLaw v) = ∏ i, ∑ a, v i a := by
  classical
  exact (Fintype.prod_sum v).symm

theorem mass_productLaw_one (v : ι → κ → ℝ) (hv : ∀ i, ∑ a, v i a = 1) :
    mass (productLaw v) = 1 := by
  rw [mass_productLaw]
  simp [hv]

set_option maxHeartbeats 900000 in
theorem marginal_productLaw (v : ι → κ → ℝ) (hv : ∀ j, ∑ b, v j b = 1)
    (i : ι) (a : κ) : marginal (productLaw v) i a = v i a := by
  classical
  let w : ι → κ → ℝ := fun j b => if j = i then
    (if b = a then v j b else 0) else v j b
  have hw (x : ι → κ) :
      (∏ j, w j (x j)) = if x i = a then productLaw v x else 0 := by
    by_cases h : x i = a
    · rw [if_pos h]
      unfold productLaw
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [w, h]
      · simp [w, hj]
    · rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [w, h])
  have hws (j : ι) : (∑ b, w j b) = if j = i then v i a else 1 := by
    by_cases h : j = i
    · subst j
      simp [w]
    · simp [w, h, hv j]
  calc
    marginal (productLaw v) i a = ∑ x : ι → κ, ∏ j, w j (x j) := by
      unfold marginal
      apply Finset.sum_congr rfl
      intro x _
      exact (hw x).symm
    _ = ∏ j, ∑ b, w j b := (Fintype.prod_sum w).symm
    _ = v i a := by simp [hws]

theorem centeredMonomial_split (π : κ → ℝ) (v : ι → κ → ℝ)
    (S : Finset ι) (y : ι → κ) :
    centeredMonomial π v S y =
      (∏ i ∈ S, v i (y i)) * ∏ i ∈ Sᶜ, π (y i) := by
  classical
  unfold centeredMonomial
  rw [Finset.prod_ite]
  congr 1
  · congr 1
    ext i
    simp
  · congr 1
    ext i
    simp

theorem delta_product (x y : ι → κ) :
    (∏ i, (if x i = y i then (1 : ℝ) else 0)) = if x = y then 1 else 0 := by
  classical
  simp only [Fintype.prod_boole, funext_iff]

theorem centeredMonomial_expansion (π : κ → ℝ) (x y : ι → κ) :
    (∑ S : Finset ι,
      centeredMonomial π (fun i a => (if x i = a then 1 else 0) - π a) S y) =
      if x = y then 1 else 0 := by
  classical
  simp_rw [centeredMonomial_split]
  rw [← Fintype.prod_add]
  simp only [sub_add_cancel]
  exact delta_product x y

theorem tensor_centered_expansion (π : κ → ℝ) (p : Tensor ι κ) :
    p = ∑ S : Finset ι, centeredInteraction π p S := by
  classical
  funext y
  simp only [Finset.sum_apply, centeredInteraction]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, centeredMonomial_expansion]
  simp [mul_ite]

theorem centeredInteraction_empty (π : κ → ℝ) (p : Tensor ι κ) :
    centeredInteraction π p ∅ = mass p • base π := by
  classical
  funext y
  simp [centeredInteraction, centeredMonomial, mass, base, productLaw,
    Finset.sum_mul]

theorem centeredInteraction_singleton (π : κ → ℝ) (p : Tensor ι κ)
    (i : ι) (y : ι → κ) :
    centeredInteraction π p {i} y =
      (marginal p i (y i) - mass p * π (y i)) *
        ∏ j ∈ ({i} : Finset ι)ᶜ, π (y j) := by
  classical
  unfold centeredInteraction
  simp_rw [centeredMonomial_split]
  simp only [Finset.prod_singleton]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hfirst : (∑ x : ι → κ, p x * (if x i = y i then 1 else 0)) =
      marginal p i (y i) := by
    simp [marginal, mul_ite]
  rw [hfirst, ← Finset.sum_mul]
  rfl

theorem centeredInteraction_singleton_zero (π : κ → ℝ) (p : Tensor ι κ)
    (hp : CommonMarginals π p) (i : ι) : centeredInteraction π p {i} = 0 := by
  funext y
  rw [centeredInteraction_singleton, hp i (y i)]
  simp

/-- A full explicit decomposition: singleton constraints remove exactly the
singleton summands; there is no assumed basis or spanning hypothesis. -/
theorem commonMarginals_decomposition (π : κ → ℝ) (p : Tensor ι κ)
    (hp : CommonMarginals π p) :
    p = mass p • base π +
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card),
        centeredInteraction π p S := by
  classical
  have hterm (S : Finset ι) : centeredInteraction π p S =
      (if S = ∅ then mass p • base π else 0) +
      (if 2 ≤ S.card then centeredInteraction π p S else 0) := by
    by_cases hS : S = ∅
    · subst S
      simp [centeredInteraction_empty]
    · by_cases hlarge : 2 ≤ S.card
      · simp [hS, hlarge]
      · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hone : S.card = 1 := by omega
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hone
        simp [centeredInteraction_singleton_zero π p hp i]
  calc
    p = ∑ S : Finset ι, centeredInteraction π p S := tensor_centered_expansion π p
    _ = (∑ S : Finset ι, if S = ∅ then mass p • base π else 0) +
        ∑ S : Finset ι, if 2 ≤ S.card then centeredInteraction π p S else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun S _ => hterm S)
    _ = mass p • base π +
        ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card),
          centeredInteraction π p S := by
      rw [Finset.sum_filter]
      simp

theorem centered_coordinate_sum (π : κ → ℝ) (hπ : ∑ a, π a = 1)
    (x : ι → κ) (i : ι) :
    (∑ a, ((if x i = a then (1 : ℝ) else 0) - π a)) = 0 := by
  classical
  rw [Finset.sum_sub_distrib, hπ]
  simp

end SBDSpan
