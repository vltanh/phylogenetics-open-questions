import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators
open MeasureTheory Finset

namespace MutationCollapseChallenge

-- BEGIN SHARED DEFINITIONS
/-- Conditional probability that a site matches, given a uniform latent variable.
For MSC--JC, b=1/4, c=3 exp(-lambda*tau)/4, and U=exp(-E), E~Exp(1). -/
noncomputable def matchChance (b c lam u : ℝ) : ℝ := b + c * u ^ lam

/-- The actual integrated all-match likelihood for a locus with k sites. -/
noncomputable def zeroProb (b c lam : ℝ) (k : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (matchChance b c lam u) ^ k

noncomputable def coefficient (b c : ℝ) (k j : ℕ) : ℝ :=
  c ^ j * b ^ (k - j) * (k.choose j : ℝ)

noncomputable def momentSum (b c lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), coefficient b c k j / (1 + lam * j)

/-- Valid matching channel, including the boundary b+c=1. -/
def Valid (b c lam : ℝ) : Prop :=
  0 ≤ b ∧ 0 < c ∧ b + c ≤ 1 ∧ 0 < lam

noncomputable def survive (b c lam : ℝ) (k : ℕ) : ℝ := 1 - zeroProb b c lam k

noncomputable def collapse {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ :=
  1 - ∏ i, (1 - q i)

noncomputable def exposure {ι : Type*} [Fintype ι] (q : ι → ℝ) : ℝ := ∑ i, q i

/-- A concrete finite joint distribution of the locus zero indicators. -/
noncomputable def indicatorMass {ι : Type*} [Fintype ι]
    (q : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i, if x i then q i else 1 - q i

noncomputable def designRisk {ι : Type*} [Fintype ι]
    (b c lam : ι → ℝ) (k : ι → ℕ) : ℝ :=
  collapse (fun i => zeroProb (b i) (c i) (lam i) (k i))

/-- Multiplicative improvement from adding one site after j extra sites.
The compulsory first site is already present. -/
noncomputable def gain (b c lam : ℝ) (j : ℕ) : ℝ :=
  survive b c lam (j + 2) / survive b c lam (j + 1)

def cells {ι : Type*} [Fintype ι] (a : ι → ℕ) : Finset (Sigma fun _ : ι => ℕ) :=
  Finset.univ.sigma (fun i => Finset.range (a i))

def SelectedDominates {ι : Type*} (R : ι → ℕ → ℝ) (a : ι → ℕ) : Prop :=
  ∀ i j, j < a i → ∀ l, R l (a l) ≤ R i j

noncomputable def bestIndex {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℕ → ℝ) (a : ι → ℕ) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => R i (a i))
    Finset.univ_nonempty)

noncomputable def greedy {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) : ℕ → (ι → ℕ)
  | 0 => fun _ => 0
  | n + 1 =>
      let a := greedy R n
      let i := bestIndex R a
      Function.update a i (a i + 1)
-- END SHARED DEFINITIONS

lemma chance_continuous (b c lam : ℝ) (hlam : 0 ≤ lam) :
    Continuous (matchChance b c lam) := by
  exact continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hlam))

lemma chance_integrable (b c lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    IntervalIntegrable (fun u => (matchChance b c lam u) ^ k) volume 0 1 :=
  ((chance_continuous b c lam hlam).pow k).intervalIntegrable 0 1

lemma chance_bounds {b c lam : ℝ} (h : Valid b c lam) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ matchChance b c lam u ∧ matchChance b c lam u ≤ 1 := by
  have hr0 := Real.rpow_nonneg hu.1 lam
  have hr1 := Real.rpow_le_one hu.1 hu.2 h.2.2.2.le
  unfold matchChance
  constructor
  · exact add_nonneg h.1 (mul_nonneg h.2.1.le hr0)
  · have hcr := mul_le_mul_of_nonneg_left hr1 h.2.1.le
    linarith [h.2.2.1]

theorem exact_zero_law (b c lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    zeroProb b c lam k = momentSum b c lam k := by
  unfold zeroProb momentSum
  calc
    (∫ u in (0 : ℝ)..1, (matchChance b c lam u) ^ k) =
        ∫ u in (0 : ℝ)..1,
          ∑ j ∈ range (k + 1), coefficient b c k j * u ^ (lam * j) := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu0 : 0 ≤ u := (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1) ▸ hu).1
      dsimp only [matchChance]
      rw [add_comm b, add_pow]
      apply sum_congr rfl
      intro j hj
      rw [mul_pow, ← Real.rpow_mul_natCast hu0 lam j]
      unfold coefficient
      ring
    _ = ∑ j ∈ range (k + 1),
        ∫ u in (0 : ℝ)..1, coefficient b c k j * u ^ (lam * j) := by
      apply intervalIntegral.integral_finsetSum
      intro j hj
      exact (intervalIntegral.intervalIntegrable_rpow (Or.inl (by positivity))).const_mul _
    _ = ∑ j ∈ range (k + 1), coefficient b c k j / (1 + lam * j) := by
      apply sum_congr rfl
      intro j hj
      have hexp : 0 < lam * (j : ℝ) + 1 := by positivity
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith : -1 < lam * (j : ℝ)))]
      simp only [Real.one_rpow, Real.zero_rpow (ne_of_gt hexp), sub_zero]
      ring

theorem zero_law_zero (b c lam : ℝ) : zeroProb b c lam 0 = 1 := by
  simp [zeroProb]

theorem zero_law_one (b c lam : ℝ) (hlam : 0 ≤ lam) :
    zeroProb b c lam 1 = b + c / (1 + lam) := by
  rw [exact_zero_law b c lam hlam]
  norm_num [momentSum, coefficient, Finset.sum_range_succ]

theorem zero_law_bounds {b c lam : ℝ} (h : Valid b c lam) (k : ℕ) :
    0 ≤ zeroProb b c lam k ∧ zeroProb b c lam k ≤ 1 := by
  have hi := chance_integrable b c lam h.2.2.2.le k
  constructor
  · have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
      (by norm_num) (f := fun _ => (0 : ℝ)) (g := fun u => matchChance b c lam u ^ k)
      (continuous_const.intervalIntegrable 0 1) hi
      (fun u hu => pow_nonneg (chance_bounds h hu).1 k)
    simpa [zeroProb] using this
  · have := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
      (by norm_num) hi (f := fun u => matchChance b c lam u ^ k)
      (g := fun _ => (1 : ℝ)) (continuous_const.intervalIntegrable 0 1)
      (fun u hu => pow_le_one₀ (chance_bounds h hu).1 (chance_bounds h hu).2)
    simpa [zeroProb] using this

theorem zero_law_antitone {b c lam : ℝ} (h : Valid b c lam) :
    Antitone (zeroProb b c lam) := by
  apply antitone_nat_of_succ_le
  intro k
  unfold zeroProb
  apply intervalIntegral.integral_mono_on (by norm_num)
    (chance_integrable b c lam h.2.2.2.le (k+1))
    (chance_integrable b c lam h.2.2.2.le k)
  intro u hu
  have hp := chance_bounds h hu
  rw [pow_succ]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hp.2 (pow_nonneg hp.1 k)

theorem zero_law_convex {b c lam : ℝ} (h : Valid b c lam) (k : ℕ) :
    zeroProb b c lam k - zeroProb b c lam (k+1) ≥
      zeroProb b c lam (k+1) - zeroProb b c lam (k+2) := by
  have hi0 := chance_integrable b c lam h.2.2.2.le k
  have hi1 := chance_integrable b c lam h.2.2.2.le (k+1)
  have hi2 := chance_integrable b c lam h.2.2.2.le (k+2)
  unfold zeroProb
  rw [← intervalIntegral.integral_sub hi0 hi1,
    ← intervalIntegral.integral_sub hi1 hi2]
  apply intervalIntegral.integral_mono_on (by norm_num) (hi1.sub hi2) (hi0.sub hi1)
  intro u hu
  have hp := chance_bounds h hu
  have hsq := mul_nonneg (pow_nonneg hp.1 k) (sq_nonneg (1-matchChance b c lam u))
  simp only [pow_succ] at *
  nlinarith

theorem survival_positive {b c lam : ℝ} (h : Valid b c lam) {k : ℕ} (hk : 1 ≤ k) :
    0 < survive b c lam k := by
  have hq := zero_law_antitone h hk
  rw [zero_law_one b c lam h.2.2.2.le] at hq
  have hd : 0 < 1 + lam := by linarith [h.2.2.2]
  have hcl : 0 < c * lam := mul_pos h.2.1 h.2.2.2
  have hfrac : c / (1 + lam) < c := (div_lt_iff₀ hd).2 (by nlinarith [hcl])
  unfold survive
  linarith [h.2.2.1]

theorem survival_monotone {b c lam : ℝ} (h : Valid b c lam) :
    Monotone (survive b c lam) := by
  intro k l hkl
  unfold survive
  linarith [zero_law_antitone h hkl]

theorem gain_positive {b c lam : ℝ} (h : Valid b c lam) (j : ℕ) :
    0 < gain b c lam j := by
  exact div_pos (survival_positive h (by omega)) (survival_positive h (by omega))

theorem gain_antitone {b c lam : ℝ} (h : Valid b c lam) :
    Antitone (gain b c lam) := by
  apply antitone_nat_of_succ_le
  intro j
  have hs1 := survival_positive h (k := j+1) (by omega)
  have hs2 := survival_positive h (k := j+2) (by omega)
  have hm := survival_monotone h (show j+1 ≤ j+2 by omega)
  have hc := zero_law_convex h (j+1)
  have hdiff : 0 ≤ survive b c lam (j+2) - survive b c lam (j+1) := sub_nonneg.mpr hm
  have hconc : survive b c lam (j+3) - survive b c lam (j+2) ≤
      survive b c lam (j+2) - survive b c lam (j+1) := by
    simp only [Nat.add_assoc] at hc
    unfold survive
    linarith
  unfold gain
  simp only [Nat.add_assoc]
  apply (div_le_div_iff₀ hs2 hs1).2
  nlinarith [mul_nonneg hs1.le (sub_nonneg.mpr hconc), sq_nonneg
    (survive b c lam (j+2) - survive b c lam (j+1))]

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

lemma bestIndex_max {ι : Type*} [Fintype ι] [Nonempty ι]
    (R : ι → ℕ → ℝ) (a : ι → ℕ) (j : ι) :
    R j (a j) ≤ R (bestIndex R a) (a (bestIndex R a)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i => R i (a i)) Finset.univ_nonempty)).2 j (mem_univ j)

theorem certificate_step {ι : Type*} [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hanti : ∀ i, Antitone (R i))
    (a : ι → ℕ) (ha : SelectedDominates R a) (i : ι)
    (hmax : ∀ l, R l (a l) ≤ R i (a i)) :
    SelectedDominates R (Function.update a i (a i+1)) := by
  intro x j hj l
  have hhead : R l (Function.update a i (a i+1) l) ≤ R l (a l) := by
    by_cases hl : l = i
    · subst l
      simpa using hanti i (Nat.le_succ (a i))
    · simp [Function.update_of_ne hl]
  by_cases hx : x = i
  · subst x
    simp only [Function.update_self] at hj
    have hcase : j < a i ∨ j = a i := by omega
    rcases hcase with hj | rfl
    · exact hhead.trans (ha i j hj l)
    · exact hhead.trans (hmax l)
  · have hj' : j < a x := by simpa [Function.update_of_ne hx] using hj
    exact hhead.trans (ha x j hj' l)

theorem greedy_certificate {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hanti : ∀ i, Antitone (R i)) (n : ℕ) :
    SelectedDominates R (greedy R n) := by
  induction n with
  | zero => intro i j hj; simp [greedy] at hj
  | succ n ih =>
      exact certificate_step R hanti (greedy R n) ih
        (bestIndex R (greedy R n)) (bestIndex_max R (greedy R n))

theorem greedy_budget {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (n : ℕ) : (∑ i, greedy R n i) = n := by
  induction n with
  | zero => simp [greedy]
  | succ n ih =>
      let a := greedy R n
      let i := bestIndex R a
      change (∑ j, Function.update a i (a i+1) j) = n+1
      rw [sum_update_of_mem (mem_univ i)]
      have hh := sum_sdiff (s₁ := ({i} : Finset ι)) (s₂ := univ)
        (subset_univ _) (f := a)
      simp only [sum_singleton] at hh
      change (∑ j, a j) = n at ih
      omega

lemma cells_card {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    (cells a).card = ∑ i, a i := by
  simp [cells, card_sigma]

lemma cells_mem {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (x : Sigma fun _ : ι => ℕ) : x ∈ cells a ↔ x.2 < a x.1 := by
  simp [cells]

/-- Equal-size collections with every left factor at most every right factor. -/
lemma all_factors_product_le {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (A B : Finset α)
    (hc : A.card = B.card)
    (hdom : ∀ x ∈ A, ∀ y ∈ B, f x ≤ f y) :
    (∏ x ∈ A, f x) ≤ ∏ y ∈ B, f y := by
  revert hc hdom
  induction A using Finset.induction_on generalizing B with
  | empty =>
      intro hc hdom
      have hb : B = ∅ := card_eq_zero.mp (by simpa using hc.symm)
      simp [hb]
  | @insert x A hx ih =>
      intro hc hdom
      have hb : B.Nonempty := card_pos.mp (by simp only [card_insert_of_notMem hx] at hc; omega)
      obtain ⟨y, hy⟩ := hb
      have he : A.card = (B.erase y).card := by
        rw [card_erase_of_mem hy]
        rw [card_insert_of_notMem hx] at hc
        omega
      have hi := ih (B.erase y) he (fun z hz w hw =>
        hdom z (mem_insert_of_mem hz) w (mem_of_mem_erase hw))
      have hxy := hdom x (mem_insert_self x A) y hy
      rw [prod_insert hx, ← mul_prod_erase B f hy]
      exact mul_le_mul hxy hi (prod_nonneg (fun z hz => hf z)) (hf y)

lemma selected_product_max {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (A B : Finset α)
    (hc : A.card = B.card)
    (hdom : ∀ x ∈ B \ A, ∀ y ∈ A \ B, f x ≤ f y) :
    (∏ x ∈ B, f x) ≤ ∏ y ∈ A, f y := by
  have hdcard : (B \ A).card = (A \ B).card := card_sdiff_comm hc.symm
  have hp := all_factors_product_le f hf (B\A) (A\B) hdcard hdom
  have hm := mul_le_mul_of_nonneg_right hp
    (prod_nonneg (fun z (_ : z ∈ A ∩ B) => hf z))
  have ha := prod_sdiff (s₁ := A ∩ B) (s₂ := A) inter_subset_left (f := f)
  have hb := prod_sdiff (s₁ := A ∩ B) (s₂ := B) inter_subset_right (f := f)
  have hsa : A \ (A ∩ B) = A \ B := by ext z; simp
  have hsb : B \ (A ∩ B) = B \ A := by ext z; simp
  rw [hsa] at ha
  rw [hsb] at hb
  simpa only [ha, hb] using hm

theorem certificate_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hnonneg : ∀ i j, 0 ≤ R i j)
    (hanti : ∀ i, Antitone (R i)) (a v : ι → ℕ)
    (hc : (∑ i, a i) = ∑ i, v i) (ha : SelectedDominates R a) :
    (∏ x ∈ cells v, R x.1 x.2) ≤ ∏ x ∈ cells a, R x.1 x.2 := by
  apply selected_product_max (fun x : Sigma fun _ : ι => ℕ => R x.1 x.2)
    (fun x => hnonneg x.1 x.2) (cells a) (cells v)
  · simpa [cells_card] using hc
  · intro x hx y hy
    have hxv := (cells_mem v x).mp (mem_sdiff.mp hx).1
    have hxa : a x.1 ≤ x.2 := by
      simpa [cells_mem] using (mem_sdiff.mp hx).2
    have hya := (cells_mem a y).mp (mem_sdiff.mp hy).1
    exact (hanti x.1 hxa).trans (ha y.1 y.2 hya x.1)

theorem greedy_optimal {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (R : ι → ℕ → ℝ) (hnonneg : ∀ i j, 0 ≤ R i j)
    (hanti : ∀ i, Antitone (R i)) (n : ℕ) (v : ι → ℕ)
    (hv : (∑ i, v i) = n) :
    (∏ x ∈ cells v, R x.1 x.2) ≤ ∏ x ∈ cells (greedy R n), R x.1 x.2 := by
  exact certificate_optimal R hnonneg hanti (greedy R n) v
    ((greedy_budget R n).trans hv.symm) (greedy_certificate R hanti n)

lemma gains_telescope {b c lam : ℝ} (h : Valid b c lam) (a : ℕ) :
    survive b c lam 1 * (∏ j ∈ range a, gain b c lam j) =
      survive b c lam (a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [prod_range_succ, ← mul_assoc, ih]
      unfold gain
      have hd := (survival_positive h (k := a+1) (by omega)).ne'
      field_simp [hd]

lemma actual_objective {ι : Type*} [Fintype ι]
    (b c lam : ι → ℝ) (h : ∀ i, Valid (b i) (c i) (lam i)) (a : ι → ℕ) :
    (∏ i, survive (b i) (c i) (lam i) (a i+1)) =
      (∏ i, survive (b i) (c i) (lam i) 1) *
        ∏ x ∈ cells a, gain (b x.1) (c x.1) (lam x.1) x.2 := by
  symm
  rw [cells, prod_sigma, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  exact gains_telescope (h i) (a i)

theorem optimal_site_allocation {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (b c lam : ι → ℝ) (h : ∀ i, Valid (b i) (c i) (lam i))
    (n : ℕ) (v : ι → ℕ) (hv : (∑ i, v i) = n) :
    designRisk b c lam
        (fun i => greedy (fun i => gain (b i) (c i) (lam i)) n i + 1) ≤
      designRisk b c lam (fun i => v i + 1) := by
  let R := fun i => gain (b i) (c i) (lam i)
  have ho := greedy_optimal R (fun i j => (gain_positive (h i) j).le)
    (fun i => gain_antitone (h i)) n v hv
  have hb : 0 ≤ ∏ i, survive (b i) (c i) (lam i) 1 :=
    prod_nonneg (fun i hi => (survival_positive (h i) (by omega)).le)
  have hm := mul_le_mul_of_nonneg_left ho hb
  rw [← actual_objective b c lam h v, ← actual_objective b c lam h (greedy R n)] at hm
  unfold designRisk collapse survive at *
  linarith

theorem balanced_allocation_optimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b c lam : ℝ) (h : Valid b c lam) (a v : ι → ℕ)
    (hc : (∑ i, a i) = ∑ i, v i) (hbal : ∀ i l, a i ≤ a l+1) :
    designRisk (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun i => a i+1) ≤
      designRisk (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun i => v i+1) := by
  have ha : SelectedDominates (fun _ : ι => gain b c lam) a := by
    intro i j hj l
    exact gain_antitone h (show j ≤ a l by have := hbal i l; omega)
  have ho := certificate_optimal (fun _ : ι => gain b c lam)
    (fun _ j => (gain_positive h j).le) (fun _ => gain_antitone h) a v hc ha
  have hb : 0 ≤ ∏ _ : ι, survive b c lam 1 :=
    prod_nonneg (fun i hi => (survival_positive h (by omega)).le)
  have hm := mul_le_mul_of_nonneg_left ho hb
  rw [← actual_objective (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun _ => h) v,
    ← actual_objective (fun _ : ι => b) (fun _ => c) (fun _ => lam) (fun _ => h) a] at hm
  unfold designRisk collapse survive at *
  linarith

end MutationCollapseChallenge
