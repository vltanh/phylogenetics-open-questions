module

public import QuartetEvidence.DirectionDefs
public import QuartetEvidence.Main

@[expose] public section

namespace QuartetEvidence
noncomputable section

theorem inverse_factor (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2) (i j z : Fin 3) :
    0 < multiplier b i j z ∧
    (multiplier b i j z)⁻¹ ≤ multiplier (-b) i j z + 2 * b^2 := by
  have h : 0 < multiplier b i j z := by
    unfold multiplier
    split_ifs <;> linarith
  refine ⟨h, (inv_le_iff_one_le_mul₀ h).mpr ?_⟩
  have ha := mul_nonneg (sq_nonneg b) (by linarith : 0 ≤ 1 - 2*b)
  have hc := mul_nonneg (sq_nonneg b) hb
  unfold multiplier
  split_ifs <;> nlinarith [sq_nonneg b]

theorem inverse_mean {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (label : Ω → Fin 3)
    (i j : Fin 3) (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2)
    (gap : 3*b ≤ mass p label i - mass p label j) :
    ∑ x, p x * (multiplier b i j (label x))⁻¹ ≤ 1 - b^2 := by
  calc
    _ ≤ ∑ x, p x * (multiplier (-b) i j (label x) + 2*b^2) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (inverse_factor b hb top i j (label x)).2 (hp x)
    _ = avg p (fun x => multiplier (-b) i j (label x)) + 2*b^2 := by
      simp only [avg, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := by
      rw [multiplier_average, hs]
      nlinarith

theorem inverse_decay {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (i j : Fin 3) (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2)
    (gap : ∀ h, 3*b ≤ mass (p h) label i - mass (p h) label j)
    (n : ℕ) (h : List Ω) :
    stopped p (fun _ => false) (fun g => (directed label i j (fun _ => b) g)⁻¹) n h ≤
      (1 - b^2)^n * (directed label i j (fun _ => b) h)⁻¹ := by
  let w := directed label i j (fun _ => b)
  have hw (g : List Ω) : 0 < w g := by
    induction g with
    | nil => exact zero_lt_one
    | cons x g ih => exact mul_pos ih (inverse_factor b hb top i j (label x)).1
  have hq : 0 ≤ 1 - b^2 := by nlinarith
  induction n generalizing h with
  | zero => simp [stopped]
  | succ n ih =>
    simp only [stopped, Bool.false_eq_true, ↓reduceIte]
    calc
      _ ≤ ∑ x, p h x * ((1 - b^2)^n * (w (x :: h))⁻¹) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih (x :: h)) (hp h x)
      _ = ((1 - b^2)^n * (w h)⁻¹) *
          ∑ x, p h x * (multiplier b i j (label x))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        simp only [w, directed, wealth, mul_inv_rev]
        ring
      _ ≤ ((1 - b^2)^n * (w h)⁻¹) * (1-b^2) :=
        mul_le_mul_of_nonneg_left (inverse_mean _ (hp h) (hs h) label i j b hb top (gap h))
          (mul_nonneg (pow_nonneg hq _) (inv_nonneg.mpr (hw h).le))
      _ = _ := by rw [pow_succ]; unfold w; ring

theorem directed_power {Ω : Type*} [Fintype Ω] (p : List Ω → Ω → ℝ)
    (hp : ∀ h x, 0 ≤ p h x) (hs : ∀ h, ∑ x, p h x = 1)
    (label : Ω → Fin 3) (i j : Fin 3) (b : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/2)
    (gap : ∀ h, 3*b ≤ mass (p h) label i - mass (p h) label j)
    (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
    stopped p (fun _ => false) (missed (directed label i j (fun _ => b)) δ) n [] ≤
      δ⁻¹ * (1 - b^2)^n := by
  let w := directed label i j (fun _ => b)
  have hw (g : List Ω) : 0 < w g := by
    induction g with
    | nil => exact zero_lt_one
    | cons x g ih => exact mul_pos ih (inverse_factor b hb top i j (label x)).1
  have bound (h : List Ω) : missed w δ h ≤ δ⁻¹ * (w h)⁻¹ := by
    rw [← mul_inv]
    unfold missed
    split
    · exact (one_le_inv₀ (mul_pos hd (hw h))).mpr (le_of_lt (by assumption))
    · exact inv_nonneg.mpr (mul_pos hd (hw h)).le
  calc
    _ ≤ stopped p (fun _ => false) (fun g => δ⁻¹ * (w g)⁻¹) n [] :=
      stopped_mono p hp _ bound _ _
    _ = δ⁻¹ * stopped p (fun _ => false) (fun g => (w g)⁻¹) n [] :=
      stopped_smul p _ _ _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
      simpa [w, directed, wealth] using inverse_decay p hp hs label i j b hb top gap n []

end
end QuartetEvidence
