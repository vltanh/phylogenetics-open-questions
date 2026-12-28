import SBDSpan.Main

noncomputable section
open scoped BigOperators
namespace SBDSpan
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def uniformBinary (_ : Bool) : ℝ := 1 / ((2 : ℕ) : ℝ)

def flipPattern (x : ι → Bool) : ι → Bool := fun i => !(x i)

def FlipInvariant (p : Tensor ι Bool) : Prop := ∀ x, p (flipPattern x) = p x

theorem binary_exists_rare (π : Bool → ℝ) (hs : ∑ a, π a = 1)
    (hne : π false ≠ 1 / 2) : ∃ a, π a < 1 / 2 := by
  by_cases h : π false < 1 / 2
  · exact ⟨false, h⟩
  · refine ⟨true, ?_⟩
    have hgt : (1 / 2 : ℝ) < π false := lt_of_le_of_ne (le_of_not_gt h) hne.symm
    simp only [Fintype.sum_bool] at hs
    linarith

theorem binary_nonuniform_signedStarMixture_iff (π : Bool → ℝ)
    (hπ : ∀ a, 0 < π a) (hs : ∑ a, π a = 1) (hne : π false ≠ 1 / 2)
    (p : Tensor ι Bool) : SignedStarMixture π p ↔ mass p = 1 ∧ CommonMarginals π p := by
  obtain ⟨a, ha⟩ := binary_exists_rare π hs hne
  exact signedStarMixture_iff π hπ hs a ha p

theorem flipPattern_involutive : Function.Involutive (@flipPattern ι) := by
  intro x
  ext i
  simp [flipPattern]

theorem binary_kernel_flip (M : ι → Bool → Bool → ℝ)
    (hM : PositiveStationary uniformBinary M) (i : ι) (r a : Bool) :
    M i r (!a) = M i (!r) a := by
  have h₀ := hM.2.1 i false
  have h₁ := hM.2.1 i true
  have h₂ := hM.2.2 i false
  simp only [Fintype.sum_bool, uniformBinary] at h₀ h₁ h₂
  cases r <;> cases a <;> simp only [Bool.not_true, Bool.not_false] <;> linarith

theorem binary_star_flip (M : ι → Bool → Bool → ℝ)
    (hM : PositiveStationary uniformBinary M) :
    FlipInvariant (star uniformBinary M) := by
  intro x
  simp only [star, Fintype.sum_bool, uniformBinary, flipPattern]
  have h₀ : (∏ i, M i false (!(x i))) = ∏ i, M i true (x i) := by
    exact Finset.prod_congr rfl (fun i _ => binary_kernel_flip M hM i false (x i))
  have h₁ : (∏ i, M i true (!(x i))) = ∏ i, M i false (x i) := by
    exact Finset.prod_congr rfl (fun i _ => binary_kernel_flip M hM i true (x i))
  rw [h₀, h₁]
  ring

def flipSubmodule : Submodule ℝ (Tensor ι Bool) where
  carrier := {p | FlipInvariant p}
  zero_mem' := by intro x; rfl
  add_mem' := by intro p q hp hq x; simp [Pi.add_apply, hp x, hq x]
  smul_mem' := by intro c p hp x; simp [Pi.smul_apply, hp x]

theorem binary_starSpan_le : starSpan (ι := ι) uniformBinary ≤ flipSubmodule := by
  apply Submodule.span_le.mpr
  rintro p ⟨M, hM, rfl⟩
  exact binary_star_flip M hM

theorem binary_monomial_flip (S : Finset ι) (x y : ι → Bool) :
    centeredMonomial uniformBinary
      (fun i a => (if flipPattern x i = a then 1 else 0) - uniformBinary a) S y =
    (-1 : ℝ) ^ S.card * centeredMonomial uniformBinary
      (fun i a => (if x i = a then 1 else 0) - uniformBinary a) S y := by
  have he (i : ι) :
      ((if flipPattern x i = y i then (1 : ℝ) else 0) - uniformBinary (y i)) =
      -((if x i = y i then (1 : ℝ) else 0) - uniformBinary (y i)) := by
    cases hx : x i <;> cases hy : y i <;> norm_num [flipPattern, uniformBinary, hx, hy]
  simp_rw [centeredMonomial_split, he, Finset.prod_neg]
  ring

theorem binary_odd_interaction_zero (p : Tensor ι Bool) (hp : FlipInvariant p)
    (S : Finset ι) (hS : Odd S.card) : centeredInteraction uniformBinary p S = 0 := by
  ext y
  have hsum : centeredInteraction uniformBinary p S y =
      (-1 : ℝ) ^ S.card * centeredInteraction uniformBinary p S y := by
    calc
      _ = ∑ x, p (flipPattern x) * centeredMonomial uniformBinary
          (fun i a => (if flipPattern x i = a then 1 else 0) - uniformBinary a) S y := by
        unfold centeredInteraction
        exact (flipPattern_involutive.bijective.sum_comp
          (fun x => p x * centeredMonomial uniformBinary
            (fun i a => (if x i = a then 1 else 0) - uniformBinary a) S y)).symm
      _ = _ := by
        simp only [binary_monomial_flip]
        unfold centeredInteraction
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [hp x]
        ring
  rw [hS.neg_one_pow] at hsum
  change centeredInteraction uniformBinary p S y = 0
  linarith

theorem binary_even_monomial_mem (S : Finset ι) (hS : Even S.card) (x : ι → Bool) :
    centeredMonomial uniformBinary
      (fun i a => (if x i = a then 1 else 0) - uniformBinary a) S ∈ starSpan uniformBinary := by
  have hπ : ∀ a, 0 < uniformBinary a := by intro a; norm_num [uniformBinary]
  have hs : ∑ a, uniformBinary a = 1 := by norm_num [uniformBinary, Fintype.sum_bool]
  apply monomial_mem_of_moment uniformBinary (rootContrast uniformBinary false)
    (fun i a => (if x i = a then 1 else 0) - uniformBinary a) hπ hs
  · exact rootContrast_mean uniformBinary hs false
  · intro i
    exact coordinateContrast_sum uniformBinary hs (x i)
  · exact rootContrast_abs uniformBinary hπ hs false
  · intro i a
    exact coordinateContrast_abs uniformBinary hπ hs (x i) a
  · rw [rootContrast_moment uniformBinary hs false, hS.neg_pow]
    norm_num only [uniformBinary, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    positivity

/-- Exact exceptional case: the entire global-complement invariant space. -/
theorem binary_starSpan_eq : starSpan (ι := ι) uniformBinary = flipSubmodule := by
  apply le_antisymm binary_starSpan_le
  intro p hp
  rw [tensor_centered_expansion uniformBinary p]
  apply Submodule.sum_mem
  intro S _
  rcases Nat.even_or_odd S.card with hS | hS
  · have he : centeredInteraction uniformBinary p S =
        ∑ x, p x • centeredMonomial uniformBinary
          (fun i a => (if x i = a then 1 else 0) - uniformBinary a) S := by
      ext y
      simp [centeredInteraction]
    rw [he]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
      (binary_even_monomial_mem S hS x)
  · rw [binary_odd_interaction_zero p hp S hS]
    exact Submodule.zero_mem _

theorem binary_mem_starSpan_iff (p : Tensor ι Bool) :
    p ∈ starSpan uniformBinary ↔ FlipInvariant p := by
  rw [binary_starSpan_eq]
  rfl

theorem binary_signedStarMixture_iff (p : Tensor ι Bool) :
    SignedStarMixture uniformBinary p ↔ mass p = 1 ∧ FlipInvariant p := by
  rw [signedStarMixture_iff_span uniformBinary (by norm_num [uniformBinary, Fintype.sum_bool]),
    binary_starSpan_eq]
  rfl

end SBDSpan
