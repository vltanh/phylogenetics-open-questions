module

public import GraphPruning.Condition
public import GraphPruning.Limits

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

open Filter Topology

theorem relative_width (x a d r : ℝ) (h : 0 < a+d) (hw : r*d ≤ x) :
    r * ((x+d)/(a+d) - x/(a+d)) ≤ x/(a+d) := by
  rw [← sub_div, add_sub_cancel_left, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw h.le

theorem refine_cost (p x d r tail loss : ℝ) (hp : p ≤ x+d)
    (hr : 0 ≤ r) (hf : x < r*d) (hd : d ≤ tail+loss) :
    (2 * loss < d → p < (r+1)*(2*tail)) ∧
    (d ≤ 2 * loss → p < (r+1)*(2*loss)) := by
  have hc : p < (r+1)*d := by linarith
  constructor
  · intro h
    exact hc.trans_le (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  · intro h
    exact hc.trans_le (mul_le_mul_of_nonneg_left h (by linarith))

/-- Every failed test increments an index that is still below a fixed bound. -/
theorem refine_limit (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r)
    (tail loss : ℕ → ℝ) (ht : Tendsto tail atTop (𝓝 0)) (hl : Tendsto loss atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ K w : ℕ, ∀ x d : ℝ, p ≤ x+d → x < r*d → d ≤ tail K + loss w →
      (2 * loss w < d → K < N) ∧ (d ≤ 2 * loss w → w < N) := by
  have ht' := (ht.const_mul 2).const_mul (r+1)
  have hl' := (hl.const_mul 2).const_mul (r+1)
  simp only [mul_zero] at ht' hl'
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((ht'.eventually (gt_mem_nhds hp)).and (hl'.eventually (gt_mem_nhds hp)))
  refine ⟨N, ?_⟩
  intro K w x d hx hf hd
  obtain ⟨a,b⟩ := refine_cost p x d r (tail K) (loss w) hx hr hf hd
  constructor
  · intro h
    exact lt_of_not_ge fun he => (hN K he).1.not_ge (a h).le
  · intro h
    exact lt_of_not_ge fun he => (hN w he).2.not_ge (b h).le

theorem yule_loss_limit (n : ℕ) (q E : ℝ) (h : 0 < q) :
    Tendsto (fun K : ℕ => (2:ℝ)^n / (1+q/2)^K) atTop (𝓝 0) ∧
      Tendsto (fun w : ℕ => E / (2:ℝ)^w) atTop (𝓝 0) := by
  exact ⟨tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (admissible_radius q h).1),
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))⟩

theorem posterior_relative (l u a b g : ℝ)
    (hl : 0 ≤ l) (_ha : 0 ≤ a) (h : 0 < l+a)
    (hl' : l ≤ u) (ha' : a ≤ b) (hu : u ≤ g*l) (hb : b ≤ g*a) (hg : 1 ≤ g) :
    u/(u+a) ≤ g^2 * (l/(l+b)) := by
  have hn : 0 ≤ g := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < u+a) (by linarith : 0 < l+b)]
  have hw : l+b ≤ g*(u+a) := by
    nlinarith [mul_le_mul_of_nonneg_left hl' hn, mul_le_mul_of_nonneg_right hg hl]
  exact (mul_le_mul hu hw (by linarith) (by positivity)).trans_eq (by ring)

end GraphPruning.Proof
