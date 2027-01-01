module

public import ReversibleGamma.Defs

@[expose] public noncomputable section

namespace ReversibleGamma

/-- Strict positivity of the weighted square of a nonzero mode. -/
theorem weight_self_pos {Ω : Type*} [Fintype Ω] {π v : Ω → ℝ}
    (hπ : ∀ x, 0 < π x) (hv : v ≠ 0) : 0 < weight π v v := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv
  simp only [weight, mul_assoc, ← sq]
  exact Finset.sum_pos' (fun y _ => mul_nonneg (hπ y).le (sq_nonneg _))
    ⟨x, Finset.mem_univ x, mul_pos (hπ x) (sq_pos_of_ne_zero hx)⟩

private theorem nonzero_orthogonal_product {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (F : Submodule ℝ (Ω → ℝ))
    (basis : ∃ v ∈ F, ∃ w ∈ F, weight π v v = 1 ∧ weight π w w = 1 ∧ weight π v w = 0) :
    ∃ v ∈ F, ∃ w ∈ F, weight π v w = 0 ∧ v * w ≠ 0 := by
  obtain ⟨v, hv, w, hw, hvv, hww, hvw⟩ := basis
  by_cases hp : v * w = 0
  · refine ⟨v + w, F.add_mem hv hw, v - w, F.sub_mem hv hw, ?_, ?_⟩
    · calc
        weight π (v + w) (v - w) = weight π v v - weight π w w := by
          unfold weight
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        _ = 0 := by rw [hvv, hww, sub_self]
    · have hv0 : v ≠ 0 := by
        intro h
        simp [h, weight] at hvv
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hv0
      change v x ≠ 0 at hx
      have hwx := (mul_eq_zero.mp (show v x * w x = 0 from congrFun hp x)).resolve_left hx
      exact Function.ne_iff.mpr ⟨x, by simp [hwx, hx]⟩
  · exact ⟨v, hv, w, hw, hvw, hp⟩

/-- When the zero-cubic space F is repeated, its centered products lie in E.
The pure and mixed fourth moments isolate the two terms with constant middle mode.  Paper `lem:multiple`. -/
theorem multiple_separation {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (E F : Submodule ℝ (Ω → ℝ)) (d t u q : ℝ)
    (hπ : ∀ x, 0 < π x)
    (basis : ∃ v ∈ F, ∃ w ∈ F, weight π v v = 1 ∧ weight π w w = 1 ∧ weight π v w = 0)
    (prod : ∀ v ∈ F, ∀ w ∈ F, centered π v w ∈ E)
    (pureEq : ∀ v ∈ F, ∀ w ∈ F, d * weight π v w ^ 2 +
      t * weight π (centered π v w) (centered π v w) = 0)
    (mixedEq : ∀ v ∈ F, ∀ w ∈ F, ∀ x ∈ E, ∀ y ∈ E,
      u * weight π v w * weight π x y + q * weight π (centered π v w) (x * y) = 0) :
    d = 0 ∧ u = 0 := by
  obtain ⟨v, hv, w, hw, hvw, hp⟩ := nonzero_orthogonal_product π F basis
  let y := centered π v v
  let z := centered π v w
  have hy : y ∈ E := prod v hv v hv
  have hz : z ∈ E := prod v hv w hw
  have hv0 : v ≠ 0 := fun h => hp (by rw [h, zero_mul])
  have hz0 : z ≠ 0 := by
    have he : z = v * w := by ext x; simp [z, centered, hvw]
    exact he ▸ hp
  have hvv := (weight_self_pos hπ hv0).ne'
  have hzz := (weight_self_pos hπ hz0).ne'
  have ht := pureEq v hv w hw
  rw [hvw, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at ht
  have ht0 := (mul_eq_zero.mp ht).resolve_right hzz
  have hd := pureEq v hv v hv
  rw [ht0, zero_mul, add_zero] at hd
  refine ⟨(mul_eq_zero.mp hd).resolve_right (pow_ne_zero 2 hvv), ?_⟩
  have hcancel : weight π z (z * y) = weight π y (z * z) := by
    unfold weight
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.mul_apply]
    ring
  have hq := mixedEq v hv w hw z hz y hy
  rw [hvw, mul_zero, zero_mul, zero_add, hcancel] at hq
  have hu := mixedEq v hv v hv z hz z hz
  rw [hq, add_zero] at hu
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hzz)).resolve_right hvv

end ReversibleGamma
