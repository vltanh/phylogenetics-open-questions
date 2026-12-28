module

public import StarStickiness.ConeEssential

@[expose] public noncomputable section

namespace StarStickinessDraft

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Classical

variable {E I X Ω : Type*} [Fintype E] [Nonempty E] [Fintype I] [Fintype X] [DecidableEq X] [MeasurableSpace Ω]

def prefixLoss (x : ℕ → E → ℝ) (m : ℕ) : (E → ℝ) → ℝ :=
  SampleLoss (fun _ : Fin m => 1) (fun i : Fin m => x i.val)

def prefixScore (x : ℕ → E → ℝ) (m : ℕ) : (E → ℝ) → (E → ℝ) → ℝ :=
  finiteScore (fun _ : Fin m => 1) (fun i : Fin m => x i.val)

omit [Fintype E] [Nonempty E] in
theorem prefix_diff (x : ℕ → E → ℝ) (m : ℕ) (z u : E → ℝ) :
    prefixLoss x m u - prefixLoss x m z = ∑ i ∈ range m, lossDelta z u (x i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => lossDelta z u (x i))]
  simp only [prefixLoss,SampleLoss,one_mul,← sum_sub_distrib]
  rfl

omit [Nonempty E] in
theorem prefix_score (x : ℕ → E → ℝ) (m : ℕ) (z d : E → ℝ) :
    prefixScore x m z d = ∑ i ∈ range m, score z d (x i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => score z d (x i))]
  simp only [prefixScore,finiteScore,one_mul]

theorem far_cost {x : ℕ → E → ℝ} {m : ℕ} {z v : E → ℝ}
    {a : ℝ} (ha : 0 < a) (h : 0 < ∑ i ∈ range m, (a - 2 * Radius (z-x i)))
    (hv : a ≤ Radius (v-z)) : prefixLoss x m z < prefixLoss x m v := by
  rw [← sub_pos,prefix_diff]
  apply (mul_pos (ha.trans_le hv) h).trans_le
  rw [mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left
    (sub_le_sub hv le_rfl) (radius_nn _)).trans (delta_coercive z v (x i))

theorem near_cost {x : ℕ → E → ℝ} {m : ℕ} {z u v : E → ℝ}
    {C : Finset (Facet E)} (hu : fits C u) (hv : fits C v) {b : ℝ}
    (hb : Radius (v-u) ≤ b) (h : prefixLoss x m z < prefixLoss x m u)
    (hd : ∀ d, elementary d → tangent C u d →
      0 < prefixLoss x m u - prefixLoss x m z + 2 * b * prefixScore x m u d) :
    prefixLoss x m z < prefixLoss x m v := by
  rcases (radius_nn (v-u)).eq_or_lt with he|hr
  · exact h.trans_eq (sample_agree he.symm _ _).symm
  let data := fun i : Fin m => x i.val
  let w := fun _ : Fin m => (1:ℝ)
  obtain ⟨d,he,ht,hs⟩ := finite_ray_bound w data hu hv hr
  have hh : 2 * prefixScore x m u (v-u) ≤ prefixLoss x m v - prefixLoss x m u := by
    refine (le_add_of_nonneg_right ?_).trans (finite_gap w data (fun _ => zero_le_one) v u)
    exact sum_nonneg fun i _ => mul_nonneg zero_le_one (sq_nonneg _)
  change Radius (v-u) * prefixScore x m u d ≤ prefixScore x m u (v-u) at hs
  rcases le_total 0 (prefixScore x m u d) with hp|hn
  · linarith [mul_nonneg hr.le hp]
  linarith [hd d he ht,mul_le_mul_of_nonpos_right hb hn]

theorem ae_eventually_finite {A : Type*} {s : Set A} (hs : s.Finite)
    {μ : Measure Ω} {p : Ω → ℕ → A → Prop}
    (h : ∀ a ∈ s, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, p ω m a) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ∀ a ∈ s, p ω m a := by
  have hh : ∀ᵐ ω ∂μ, ∀ a ∈ s, ∀ᶠ m in atTop, p ω m a :=
    (ae_ball_iff hs.countable).mpr h
  exact hh.mono fun _ h' => hs.eventually_all.mpr h'

end StarStickinessDraft
