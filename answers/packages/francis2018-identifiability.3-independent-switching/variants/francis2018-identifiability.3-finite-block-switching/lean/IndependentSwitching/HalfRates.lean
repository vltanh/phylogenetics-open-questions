import IndependentSwitching.RateRecovery
import IndependentSwitching.HalfDefs

/-! Exact row-class reduction for half-rate coordinates. This is matrix-level
recovery; no HMM identification theorem at singular transitions is asserted. -/

open scoped BigOperators Classical
noncomputable section

namespace IndependentSwitching

universe u v w

section DistinctRows

variable {I : Type u} [Fintype I] [DecidableEq I]

theorem cube_transition_symmetric (p : I → ℝ) (x y : I → Bool) :
    cubeTransition p x y = cubeTransition p y x := by
  unfold cubeTransition
  apply Finset.prod_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> simp [bitTransition]

theorem cube_rows_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x y : I → Bool) :
    sameTransitionRow (cubeTransition p) x y ↔ x = y := by
  constructor
  · intro h
    let q : I → ℝ := fun i => squaredRate (p i)
    have hq : ∀ i, 0 < q i ∧ q i < 1 / 2 :=
      fun i => squared_rate_range _ (hp i) (hh i)
    have hs : matrixSquare (cubeTransition p) y x =
        matrixSquare (cubeTransition p) x x := by
      unfold matrixSquare
      apply Finset.sum_congr rfl
      intro z _
      rw [h z]
    have he : cubeTransition q y x = cubeTransition q x x := by
      simpa only [cube_transition_square] using hs
    have hb : cubeBetween x x y := (cube_interval_iff q hq x x y).mp (by
      rw [cube_transition_symmetric q x y, he])
    funext i
    exact (hb i rfl).symm
  · rintro rfl
    intro z
    rfl

end DistinctRows

section HalfRateQuotient

variable {I : Type u} {J : Type v} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem half_kernel_formula (p : I → ℝ) (x y : (I → Bool) × (J → Bool)) :
    halfKernel p x y = cubeTransition p x.1 y.1 / (2 : ℝ) ^ Fintype.card J := by
  have hb (a b : Bool) : bitTransition (1 / 2 : ℝ) a b = 1 / 2 := by
    cases a <;> cases b <;> norm_num [bitTransition]
  unfold halfKernel cubeTransition
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  simp_rw [hb]
  simp only [Finset.prod_const, Finset.card_univ, one_div_pow]
  ring

theorem half_rows_iff (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x y : (I → Bool) × (J → Bool)) :
    sameTransitionRow (halfKernel p) x y ↔ x.1 = y.1 := by
  have hd : (2 : ℝ) ^ Fintype.card J ≠ 0 := by positivity
  constructor
  · intro h
    apply (cube_rows_iff p hp hh x.1 y.1).mp
    intro z
    have hz := h (z, fun _ => false)
    simp only [half_kernel_formula] at hz
    field_simp [hd] at hz
    exact hz
  · intro h z
    simp only [half_kernel_formula]
    rw [h]

theorem half_class_size (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hh : ∀ i, p i ≠ 1 / 2) (x : (I → Bool) × (J → Bool)) :
    Fintype.card {y : (I → Bool) × (J → Bool) // sameTransitionRow (halfKernel p) x y} =
      2 ^ Fintype.card J := by
  classical
  let e : {y : (I → Bool) × (J → Bool) // sameTransitionRow (halfKernel p) x y} ≃
      (J → Bool) :=
    { toFun := fun y => y.val.2
      invFun := fun b => ⟨(x.1, b), (half_rows_iff p hp hh x _).mpr rfl⟩
      left_inv := by
        intro y
        apply Subtype.ext
        apply Prod.ext
        · exact (half_rows_iff p hp hh x y.val).mp y.property
        · rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card (J → Bool) := Fintype.card_congr e
    _ = 2 ^ Fintype.card J := by simp [Fintype.card_fun]

theorem half_aggregate (p : I → ℝ) (x y : I → Bool) (a : J → Bool) :
    (∑ b : J → Bool, halfKernel p (x, a) (y, b)) = cubeTransition p x y := by
  simp only [half_kernel_formula, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (J → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card J := by
    simp [Fintype.card_fun]
  rw [hc]
  have hd : (2 : ℝ) ^ Fintype.card J ≠ 0 := by positivity
  field_simp [hd]

end HalfRateQuotient

end IndependentSwitching
