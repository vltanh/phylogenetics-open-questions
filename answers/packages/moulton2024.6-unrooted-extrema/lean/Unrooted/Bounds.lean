module

public import Unrooted.Trees

@[expose] public section

namespace Unrooted

open scoped BigOperators
noncomputable section

theorem pow_ratio_monotone (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    b * 2^(a-1) ≤ a * 2^(b-1) := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have hb : 1 ≤ b := by omega
    have he : b-1+1 = b := by omega
    have hmul : 2^b = 2^(b-1) * 2 := by rw [← pow_succ, he]
    simp only [Nat.add_sub_cancel]
    rw [hmul]
    nlinarith [Nat.zero_le (2^(a-1))]

theorem scalar_pa_ratio (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1))
    (hql : 2 ≤ c → 2 ≤ q) :
    (1 : ℝ)/(2*q) ≤ paRatio n * (1/(2*c)) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (2 : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
  by_cases he : c = 1
  · have hqe : q = 1 := by simp [he] at hqu; omega
    subst c; subst q
    unfold paRatio
    norm_num
    linarith
  · have hc2 : 2 ≤ c := by omega
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hql hc2
    have hcnR : (c : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast hcn
    calc
      (1 : ℝ)/(2*q) ≤ 1/4 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
        nlinarith
      _ ≤ ((n-1 : ℕ) : ℝ)/(4*c) := by
        apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
        nlinarith
      _ = paRatio n * (1/(2*c)) := by unfold paRatio; field_simp [ne_of_gt hcR]; ring

theorem scalar_fp_ratio (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1)) :
    (1 : ℝ)/(2*c) ≤ fpRatio n * (1/(2*q)) := by
  have hp := pow_ratio_monotone c (n-1) hc hcn
  have he : n-1-1 = n-2 := by omega
  rw [he] at hp
  have hprod : (n-1)*q ≤ c*2^(n-2) :=
    (Nat.mul_le_mul_left (n-1) hqu).trans hp
  have hprodR : ((n-1 : ℕ) : ℝ)*q ≤ (c : ℝ)*2^(n-2) := by exact_mod_cast hprod
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  calc
    (1 : ℝ)/(2*c) ≤ 2^(n-2)/(2*q*((n-1 : ℕ) : ℝ)) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    _ = fpRatio n * (1/(2*q)) := by unfold fpRatio; field_simp [ne_of_gt hqR, ne_of_gt hnR]

theorem scalar_pa_gap (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1))
    (hql : 2 ≤ c → 2 ≤ q) :
    (1 : ℝ)/(2*q) - 1/(2*c) ≤ paGap n := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hnR : (0 : ℝ) < (n-1 : ℕ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hn2R : (2 : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast (show 2 ≤ n-1 by omega)
  by_cases he : c = 1
  · have hqe : q = 1 := by simp [he] at hqu; omega
    subst c; subst q
    have hz : (1 : ℝ)/(2*((n-1 : ℕ) : ℝ)) ≤ 1/4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    unfold paGap
    push_cast
    rw [sub_self]
    exact sub_nonneg.mpr hz
  · have hc2 : 2 ≤ c := by omega
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hql hc2
    have hcnR : (c : ℝ) ≤ (n-1 : ℕ) := by exact_mod_cast hcn
    have hp : (1 : ℝ)/(2*q) ≤ 1/4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    have hf : (1 : ℝ)/(2*((n-1 : ℕ) : ℝ)) ≤ 1/(2*c) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    unfold paGap
    linarith

theorem gap_sequence_bound (c : ℕ) (hc : 1 ≤ c) :
    (1 : ℝ)/(2*c) - 1/(2*2^(c-1)) ≤ 11/160 := by
  by_cases hsmall : c ≤ 7
  · interval_cases c <;> norm_num
  · have hc8 : (8 : ℝ) ≤ c := by exact_mod_cast (show 8 ≤ c by omega)
    have hp : (0 : ℝ) ≤ 1/(2*2^(c-1)) := by positivity
    have hf : (1 : ℝ)/(2*c) ≤ 1/16 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
      nlinarith
    linarith

theorem scalar_fp_gap (n c q : ℕ) (hn : 3 ≤ n) (hc : 1 ≤ c)
    (hcn : c ≤ n-1) (hq : 1 ≤ q) (hqu : q ≤ 2^(c-1)) :
    (1 : ℝ)/(2*c) - 1/(2*q) ≤ fpGap n := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hquR : (q : ℝ) ≤ 2^(c-1) := by exact_mod_cast hqu
  have hp : (1 : ℝ)/(2*2^(c-1)) ≤ 1/(2*q) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have hf : (1 : ℝ)/(2*c) - 1/(2*2^(c-1)) ≤ fpGap n := by
    by_cases hsmall : n ≤ 5
    · interval_cases n <;> interval_cases c <;> norm_num [fpGap] at *
    · have h3 : ¬n ≤ 3 := by omega
      have h4 : n ≠ 4 := by omega
      have h5 : n ≠ 5 := by omega
      simpa [fpGap, h3, h4, h5] using gap_sequence_bound c hc
  linarith

/-- All four upper bounds hold for the actual coefficients of every marked unrooted tree. -/
theorem coefficient_bounds (v : View) (h : v.Valid) (hn : 3 ≤ v.taxa) :
    pa v ≤ paRatio v.taxa * fp v ∧ fp v ≤ fpRatio v.taxa * pa v ∧
    pa v - fp v ≤ paGap v.taxa ∧ fp v - pa v ≤ fpGap v.taxa := by
  have hc := near_pos v
  have hcn := near_bound v h
  have hq := product_pos v h
  have hqu := product_upper v h
  have hql := product_lower v h
  exact ⟨scalar_pa_ratio _ _ _ hn hc hcn hq hqu hql,
    scalar_fp_ratio _ _ _ hn hc hcn hq hqu,
    scalar_pa_gap _ _ _ hn hc hcn hq hqu hql,
    scalar_fp_gap _ _ _ hn hc hcn hq hqu⟩

end
end Unrooted
