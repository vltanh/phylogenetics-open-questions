import ShrinkingEdge.Sampling

namespace ShrinkingEdge
open scoped BigOperators
open Filter Topology
noncomputable section

theorem bad_fit_tends_zero {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ → α → ℝ) (hp : ∀ n, IsLaw (p n)) (hp0 : ∀ n a, 0 < p n a)
    (wrong : (α → ℝ) → Prop) (δ : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hδ : ∀ n, 0 < δ n)
    (hwrong : ∀ n q, wrong q → IsLaw q ∧ δ n ≤ L * l1 (p n) q)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop atTop) :
    Tendsto (fun n => probability (p n) n (badFit (p n) wrong)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (probability_bounds (p n) (hp n) n (badFit (p n) wrong)).1) ?_
    ((tendsto_const_nhds (x := 16 * L ^ 2 * ((Fintype.card α : ℝ) - 1))).div_atTop hscale)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact bad_fit_risk (p n) (hp n) (hp0 n) wrong (δ n) L (hδ n) hL (hwrong n) n hn

theorem good_fit_tends_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℕ → α → ℝ) (hp : ∀ n, IsLaw (p n)) (hp0 : ∀ n a, 0 < p n a)
    (wrong : (α → ℝ) → Prop) (δ : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hδ : ∀ n, 0 < δ n)
    (hwrong : ∀ n q, wrong q → IsLaw q ∧ δ n ≤ L * l1 (p n) q)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * δ n ^ 2) atTop atTop) :
    Tendsto (fun n => 1 - probability (p n) n (badFit (p n) wrong)) atTop (𝓝 1) := by
  have h := bad_fit_tends_zero p hp hp0 wrong δ L hL hδ hwrong hscale
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- The correlation signal also allows pendant parameters to vary. -/
theorem signal_scale_dominates (A y : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hA : ∀ n, a ≤ A n) (hy : ∀ n, y n ∈ Set.Icc (0 : ℝ) 1)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * (1 - y n) ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * (A n * (1 - y n ^ 2)) ^ 2) atTop atTop := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  apply tendsto_atTop_mono (f := fun n : ℕ => a ^ 2 * ((n : ℝ) * (1 - y n) ^ 2))
    (fun n => ?_) (Filter.Tendsto.const_mul_atTop ha2 hscale)
  have hbase : 0 ≤ a * (1 - y n) := mul_nonneg ha.le (sub_nonneg.mpr (hy n).2)
  have hprod := mul_nonneg (hy n).1 (sub_nonneg.mpr (hy n).2)
  have hy2 : 1 - y n ≤ 1 - y n ^ 2 := by nlinarith
  have hbig : a * (1 - y n) ≤ A n * (1 - y n ^ 2) := by
    calc
      _ ≤ a * (1 - y n ^ 2) := mul_le_mul_of_nonneg_left hy2 ha.le
      _ ≤ A n * (1 - y n ^ 2) := mul_le_mul_of_nonneg_right (hA n) (by nlinarith [(hy n).1, (hy n).2])
  have hsq := mul_self_le_mul_self hbase hbig
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm := mul_le_mul_of_nonneg_left hsq hn
  nlinarith

theorem exp_edge_comparison (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  have hpos : 0 < t + 1 := by linarith
  have he := Real.add_one_le_exp t
  have hi := one_div_le_one_div_of_le hpos he
  rw [one_div, ← Real.exp_neg] at hi
  have hid : 1 - 1 / (t + 1) = t / (t + 1) := by field_simp; ring
  have hf : t / 2 ≤ t / (t + 1) := by
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos).2
    have hp := mul_nonneg ht (sub_nonneg.mpr ht1)
    nlinarith
  have hneg := Real.add_one_le_exp (-t)
  constructor
  · have hh : t / (t + 1) ≤ 1 - Real.exp (-t) := by rw [← hid]; linarith
    exact le_trans hf hh
  · linarith

theorem length_scale_to_fidelity (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ᶠ n in atTop, t n ≤ 1)
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * t n ^ 2) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-t n)) ^ 2) atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun n : ℕ => (1 / 4 : ℝ) * ((n : ℝ) * t n ^ 2))
    ?_ (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) hscale)
  filter_upwards [hsmall] with n hn
  have hh := (exp_edge_comparison (t n) (ht n) hn).1
  have hs := mul_self_le_mul_self (div_nonneg (ht n) (by norm_num : (0 : ℝ) ≤ 2)) hh
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  nlinarith

end
end ShrinkingEdge
