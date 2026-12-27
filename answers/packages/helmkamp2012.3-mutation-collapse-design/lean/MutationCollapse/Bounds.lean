import MutationCollapse.Law

set_option autoImplicit false
open scoped BigOperators
open MeasureTheory Finset

namespace MutationCollapse

lemma coefficients_sum (b c : ℝ) (k : ℕ) :
    (∑ j ∈ range (k+1), coefficient b c k j) = (b+c)^k := by
  simpa [coefficient, add_comm] using (add_pow c b k).symm

lemma coefficient_nonnegative {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (k j : ℕ) :
    0 ≤ coefficient b c k j := by
  unfold coefficient
  positivity

lemma coefficient_step (b c : ℝ) (n j : ℕ) (hj : j ≤ n) :
    (((n+1 : ℕ) : ℝ) - (j : ℝ)) * coefficient b c (n+1) j =
      ((n+1 : ℕ) : ℝ) * b * coefficient b c n j := by
  have hnj : j ≤ n+1 := by omega
  have hchoose : (n.choose j : ℝ) * (n+1) =
      ((n+1).choose j : ℝ) * ((n+1 : ℝ) - j) := by
    have hh := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_mul_succ_eq n j)
    push_cast [Nat.cast_sub hnj] at hh
    simpa using hh
  have hexp : n+1-j = (n-j)+1 := by omega
  simp only [coefficient, hexp, pow_succ]
  push_cast
  linear_combination -(c^j * b^(n-j) * b) * hchoose

theorem zero_law_recurrence (b c lam : ℝ) (hlam : 0 ≤ lam) (n : ℕ) :
    (1 + lam * (n+1)) * zeroProb b c lam (n+1) =
      (b+c)^(n+1) + lam * (n+1) * b * zeroProb b c lam n := by
  rw [exact_zero_law b c lam hlam, exact_zero_law b c lam hlam]
  unfold momentSum
  rw [← coefficients_sum b c (n+1), sum_range_succ]
  rw [sum_range_succ (f := fun j => coefficient b c (n+1) j)]
  rw [mul_add, mul_sum, mul_sum]
  have ht : ∀ j ∈ range (n+1),
      (1+lam*(n+1)) * (coefficient b c (n+1) j / (1+lam*j)) =
      coefficient b c (n+1) j +
        lam*(n+1)*b * (coefficient b c n j / (1+lam*j)) := by
    intro j hj
    have hd : 1 + lam*(j:ℝ) ≠ 0 := ne_of_gt (by positivity)
    have hr := coefficient_step b c n j (Nat.le_of_lt_succ (mem_range.mp hj))
    push_cast at hr ⊢
    field_simp [hd]
    linear_combination lam * hr
  rw [sum_congr rfl ht, sum_add_distrib]
  have hd : 1 + lam*((n+1:ℕ):ℝ) ≠ 0 := ne_of_gt (by positivity)
  have hend : (1 + lam*(n+1)) *
      (coefficient b c (n+1) (n+1) / (1+lam*((n+1:ℕ):ℝ))) =
      coefficient b c (n+1) (n+1) := by
    push_cast
    field_simp [hd]
  rw [hend]
  ring

theorem zero_law_lower {b c lam : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hlam : 0 ≤ lam) (k : ℕ) :
    (b+c)^k / (1+lam*k) ≤ zeroProb b c lam k := by
  rw [exact_zero_law b c lam hlam, ← coefficients_sum b c k]
  unfold momentSum
  rw [sum_div]
  apply sum_le_sum
  intro j hj
  apply div_le_div_of_nonneg_left (coefficient_nonnegative hb hc k j)
    (by positivity)
  have hle : (j:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hle hlam) 1

theorem unit_rate_closed_form (b c : ℝ) (hc : c ≠ 0) (k : ℕ) :
    zeroProb b c 1 k = ((b+c)^(k+1) - b^(k+1)) / (c*(k+1)) := by
  unfold zeroProb matchChance
  simp only [Real.rpow_one]
  rw [intervalIntegral.integral_comp_add_mul (fun x : ℝ => x^k) hc b]
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul]
  rw [integral_pow]
  push_cast
  field_simp [hc] <;> ring

theorem zero_law_upper {b c lam : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hlam : 0 < lam) (k : ℕ) :
    zeroProb b c lam k ≤
      ((b+c)^(k+1) - b^(k+1)) / (c*(k+1)*min 1 lam) := by
  have hd : 0 < min 1 lam := lt_min (by norm_num) hlam
  have hle : zeroProb b c lam k ≤ zeroProb b c 1 k / min 1 lam := by
    rw [exact_zero_law b c lam hlam.le, exact_zero_law b c 1 (by norm_num)]
    unfold momentSum
    rw [sum_div]
    apply sum_le_sum
    intro j hj
    rw [div_div]
    apply div_le_div_of_nonneg_left (coefficient_nonnegative hb hc.le k j)
      (by positivity)
    have hm1 := min_le_left (1:ℝ) lam
    have hml := min_le_right (1:ℝ) lam
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have hmul := mul_le_mul_of_nonneg_right hml hj0
    nlinarith [hm1, hmul]
  rw [unit_rate_closed_form b c hc.ne'] at hle
  simpa [div_div, mul_assoc] using hle

theorem uniform_kernel_bounds {b c lam : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hlam : 0 < lam) (k : ℕ) :
    (b+c)^k / ((k+1)*max 1 lam) ≤ zeroProb b c lam k ∧
      zeroProb b c lam k ≤ (b+c)^(k+1) / (c*(k+1)*min 1 lam) := by
  constructor
  · apply le_trans _ (zero_law_lower hb hc.le hlam.le k)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hm1 := le_max_left (1:ℝ) lam
    have hml := le_max_right (1:ℝ) lam
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_right hml hk0
    nlinarith [hm1, hmul]
  · apply le_trans (zero_law_upper hb hc hlam k)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := pow_nonneg hb (k+1)
    linarith

lemma product_bounds {α : Type*} (s : Finset α) (q : α → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ ∏ i ∈ s, (1-q i) ∧ (∏ i ∈ s, (1-q i)) ≤ 1 := by
  constructor
  · exact prod_nonneg (fun i hi => sub_nonneg.mpr (hq i hi).2)
  · exact prod_le_one₀ (fun i hi => sub_nonneg.mpr (hq i hi).2)
      (fun i hi => by linarith [(hq i hi).1])

lemma finite_union_bound {α : Type*} (s : Finset α) (q : α → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    1 - (∏ i ∈ s, (1-q i)) ≤ ∑ i ∈ s, q i := by
  classical
  revert hq
  induction s using Finset.induction_on with
  | empty => intro hq; simp
  | @insert i s hi ih =>
      intro hq
      have hqs := fun j hj => hq j (mem_insert_of_mem hj)
      have hqi := hq i (mem_insert_self i s)
      have hi' := ih hqs
      have hp := product_bounds s q hqs
      rw [prod_insert hi, sum_insert hi]
      have hmul := mul_le_mul_of_nonneg_left hp.2 hqi.1
      nlinarith [hmul]

lemma product_reciprocal_bound {α : Type*} (s : Finset α) (q : α → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    (1 + ∑ i ∈ s, q i) * (∏ i ∈ s, (1-q i)) ≤ 1 := by
  classical
  revert hq
  induction s using Finset.induction_on with
  | empty => intro hq; simp
  | @insert i s hi ih =>
      intro hq
      have hqs := fun j hj => hq j (mem_insert_of_mem hj)
      have hqi := hq i (mem_insert_self i s)
      have hi' := ih hqs
      have hp := product_bounds s q hqs
      have hs : 0 ≤ ∑ j ∈ s, q j := sum_nonneg (fun j hj => (hqs j hj).1)
      rw [prod_insert hi, sum_insert hi]
      have h0 := mul_nonneg (mul_nonneg hqi.1 hs) hp.1
      have h1 := mul_nonneg (sq_nonneg (q i)) hp.1
      nlinarith

theorem finite_risk_bounds {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    exposure q / (1+exposure q) ≤ collapse q ∧ collapse q ≤ exposure q := by
  have hs : 0 ≤ exposure q := sum_nonneg (fun i hi => (hq i).1)
  constructor
  · unfold collapse
    apply (div_le_iff₀ (by positivity : 0 < 1+exposure q)).2
    have := product_reciprocal_bound univ q (fun i hi => hq i)
    change (1+exposure q)*(∏ i, (1-q i)) ≤ 1 at this
    nlinarith
  · exact finite_union_bound univ q (fun i hi => hq i)

theorem indicator_mass_nonnegative {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ι → Bool) :
    0 ≤ indicatorMass q x := by
  unfold indicatorMass
  apply prod_nonneg
  intro i hi
  split_ifs
  · exact (hq i).1
  · linarith [(hq i).2]

theorem indicator_mass_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    (∑ x : ι → Bool, indicatorMass q x) = 1 := by
  classical
  unfold indicatorMass
  rw [← Fintype.prod_sum (fun i b => if b then q i else 1 - q i : ι → Bool → ℝ)]
  simp [Fintype.sum_bool]

theorem literal_failure_probability {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    (∑ x ∈ Finset.univ.erase (fun _ : ι => false), indicatorMass q x) = collapse q := by
  classical
  have hs := sum_erase_add (s := (univ : Finset (ι → Bool)))
    (f := indicatorMass q) (mem_univ (fun _ : ι => false))
  have hz : indicatorMass q (fun _ : ι => false) = ∏ i, (1-q i) := by
    simp [indicatorMass]
  rw [indicator_mass_sum, hz] at hs
  unfold collapse
  linarith

theorem finite_survival_lower {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (r : ℝ) (hr : r < 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ r) :
    Real.exp (-exposure q / (1-r)) ≤ 1-collapse q := by
  have hqi : ∀ i, 0 < 1-q i := fun i => by linarith [(hq i).2]
  have hlog : ∀ i, -q i / (1-r) ≤ Real.log (1-q i) := by
    intro i
    have hl := Real.one_sub_inv_le_log_of_pos (hqi i)
    have hd : 0 < 1-r := by linarith
    have hfrac : q i / (1-q i) ≤ q i / (1-r) :=
      div_le_div_of_nonneg_left (hq i).1 hd (by linarith [(hq i).2])
    have heq : 1 - (1-q i)⁻¹ = -q i / (1-q i) := by
      field_simp [(hqi i).ne']
      ring
    rw [heq, neg_div] at hl
    rw [neg_div]
    exact (neg_le_neg hfrac).trans hl
  have hs := sum_le_sum (s := (univ : Finset ι)) (fun i hi => hlog i)
  rw [← sum_div, sum_neg_distrib, ← Real.log_prod (fun i hi => (hqi i).ne')] at hs
  have hp : 0 < ∏ i, (1-q i) := prod_pos (fun i hi => hqi i)
  apply (Real.exp_le_exp.mpr hs).trans_eq
  simpa [collapse, exposure] using Real.exp_log hp

end MutationCollapse
