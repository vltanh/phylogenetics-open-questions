module

public import CriticalCensus.Score

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

theorem gaussian_balanced {d : ℕ} {V : Channel d} (hd : 0 < d) (hV : V.PosDef)
    (x : Vec d) : balanced (fun z => density V (z-x)) x := by
  obtain ⟨hp, _, hi, he⟩ := density_law hd hV x
  refine ⟨hp, hi, he, fun u => ?_⟩
  have hscore : weightedScore V x (V.mulVec u) =
      fun z => dotProduct u (z-x) * density V (z-x) := by
    funext z
    rw [weightedScore, dotProduct_comm (V.mulVec u),
      hV.isHermitian.isSymm.dotProduct_mulVec_comm, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hV.det_pos.ne'), Matrix.one_mulVec,
      mul_comm]
  simpa only [hscore] using score_moments hd hV x (V.mulVec u)

private theorem subtract_affine {d : ℕ} {p f : Vec d → ℝ} {x : Vec d}
    (hp : balanced p x) (hf : box f) (hm : Measurable f) (c : ℝ) (u : Vec d) :
    Integrable (fun z => (f z - c - dotProduct u (z-x)) * p z) ∧
      (∫ z, (f z - c - dotProduct u (z-x)) * p z) = (∫ z, f z * p z) - c := by
  obtain ⟨_, hi, he, hlin⟩ := hp
  obtain ⟨hu, hu₀⟩ := hlin u
  have hfi := hi.bdd_mul hm.aestronglyMeasurable (c := 1) (.of_forall fun z => by
    rw [Real.norm_of_nonneg (hf z).1]
    exact (hf z).2)
  have hc := hi.const_mul c
  simp only [sub_mul]
  refine ⟨(hfi.sub' hc).sub' hu, ?_⟩
  rw [integral_sub (hfi.sub' hc) hu, integral_sub hfi hc, integral_const_mul, he, mul_one,
    hu₀, sub_zero]

theorem compare_tests {d : ℕ} {p q : Vec d → ℝ} {x : Vec d} {L : ℝ}
    (hp : balanced p x) (hq : balanced q x) (hi : Integrable (weighted p q x))
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) (hL : 0 ≤ L)
    (ht : quadraticError L f ∨ L = 1) :
    |(∫ z, f z * p z) - ∫ z, f z * q z| ≤ L * ∫ z, weighted p q x z := by
  obtain ⟨c, u, hbound⟩ : ∃ c : ℝ, ∃ u : Vec d, ∀ z,
      |f z - c - dotProduct u (z-x)| ≤ L * (1 + ‖z-x‖^2) := by
    rcases ht with ht | rfl
    · obtain ⟨u, hu⟩ := ht x
      refine ⟨f x, u, fun z => ?_⟩
      have h := hu (z-x)
      rw [add_sub_cancel] at h
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hL)
    · refine ⟨0, 0, fun z => ?_⟩
      rw [zero_dotProduct, sub_zero, sub_zero, abs_of_nonneg (hf z).1, one_mul]
      exact (hf z).2.trans (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨hip, ep⟩ := subtract_affine hp hf hm c u
  obtain ⟨hiq, eq⟩ := subtract_affine hq hf hm c u
  rw [← sub_sub_sub_cancel_right _ _ c, ← ep, ← eq, ← integral_sub hip hiq,
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul L) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, weighted, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound z) (abs_nonneg _)

theorem remove_noise {d : ℕ} {p : Vec d → ℝ} {x : Vec d} {L : ℝ}
    (hp : balanced p x) (hi : Integrable (fun z => ‖z-x‖^2 * p z))
    {f : Vec d → ℝ} (hf : box f) (hm : Measurable f) (ht : quadraticError L f) :
    |f x - ∫ z, f z * p z| ≤ L * ∫ z, ‖z-x‖^2 * p z := by
  obtain ⟨u, hu⟩ := ht x
  have he := (subtract_affine hp hf hm (f x) u).2
  rw [abs_sub_comm, ← he, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul L) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.1 z), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hp.1 z)
  simpa only [add_sub_cancel] using hu (z-x)

end CriticalCensus
