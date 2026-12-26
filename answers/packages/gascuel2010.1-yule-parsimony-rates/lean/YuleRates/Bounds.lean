module
public import YuleRates.Linear
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma tie_le_third (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) : e u ≤ 1/3 := by
  have hc : ContinuousOn e (Icc 0 u) :=
    fun t ht => (h.de t ht.1).continuousAt.continuousWithinAt
  apply image_le_of_deriv_right_lt_deriv_boundary
    (f' := fun t => tieFlow (x t) (e t)) (B := fun _ : ℝ => 1/3) (B' := fun _ => 0)
    hc (fun t ht => (h.de t ht.1).hasDerivWithinAt)
    (by rw [h.e0]; norm_num) (fun t => hasDerivAt_const t (1/3 : ℝ))
    (fun t ht he => ?_) ⟨hu,le_rfl⟩
  have hp := bias_positive r x e h t ht.1
  unfold tieFlow
  rw [he]
  nlinarith [sq_pos_of_pos hp]

lemma tie_lt_third (r : ℝ) (x e : ℝ → ℝ) (h : Trajectory r x e)
    (u : ℝ) (hu : 0 ≤ u) : e u < 1/3 := by
  by_cases hz : u = 0
  · subst u; rw [h.e0]; norm_num
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
  by_contra! hge
  have heq := le_antisymm (tie_le_third r x e h u hu) hge
  have hmax : IsLocalMax e u := by
    filter_upwards [Ici_mem_nhds hup] with t ht
    rw [heq]
    exact tie_le_third r x e h t ht
  have hd := hmax.hasDerivAt_eq_zero (h.de u hu)
  have hp := bias_positive r x e h u hu
  unfold tieFlow at hd
  rw [heq] at hd
  nlinarith [sq_pos_of_pos hp]

end YuleRates
