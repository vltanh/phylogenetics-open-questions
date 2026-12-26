module
public import RandomTreeDistance.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RandomTreeDistance
open Finset Filter
open scoped Classical

theorem distance_defined_iff {sites : ℕ} (x : Pattern sites) (hs : 0 < sites) :
    empiricalDistance x ≠ none ↔ sites < 2 * agreeCount x := by
  have hsReal : (0 : ℝ) < (sites : ℝ) := by exact_mod_cast hs
  have hcorr : 0 < empiricalCorrelation x ↔ sites < 2 * agreeCount x := by
    unfold empiricalCorrelation
    rw [sub_pos, lt_div_iff₀ hsReal, one_mul]
    constructor <;> intro h <;> exact_mod_cast h
  by_cases hc : 0 < empiricalCorrelation x
  · simp [empiricalDistance, hs, hc, hcorr.mp hc]
  · have hnot : ¬ sites < 2 * agreeCount x := fun h => hc (hcorr.mpr h)
    simp [empiricalDistance, hs, hc, hnot]

theorem likelihood_moments (sites : ℕ) (r : ℝ) :
    fairExpectation sites (likelihood r) = 1 ∧
    fairExpectation sites (fun x => likelihood r x ^ 2) = (1 + r ^ 2) ^ sites := by
  have moment (g : Bool → ℝ) :
      (∑ x : Pattern sites, ∏ i, g (x i)) = (g true + g false)^sites := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin sites => Bool) (fun _ b => g b)]
    simp
  unfold fairExpectation likelihood
  constructor
  · rw [moment (fun b => 1 + r * siteSign b)]
    have eq : (1 + r * siteSign true) + (1 + r * siteSign false) = 2 := by
      simp [siteSign]
      ring
    rw [eq, div_self (by positivity)]
  · simp_rw [← prod_pow]
    rw [moment (fun b => (1 + r * siteSign b)^2)]
    have eq : (1 + r * siteSign true)^2 + (1 + r * siteSign false)^2 = (1 + r^2)*2 := by
      simp [siteSign]
      ring
    rw [eq, mul_pow, mul_div_cancel_right₀ _ (by positivity)]

private theorem fair_deviation (sites : ℕ) (r : ℝ) :
    ∑ x : Pattern sites, |likelihood r x - 1| ≤
      2^sites * Real.sqrt ((1 + r^2)^sites - 1) := by
  obtain ⟨mean, second⟩ := likelihood_moments sites r
  unfold fairExpectation at mean second
  rw [div_eq_iff (by positivity), one_mul] at mean
  rw [div_eq_iff (by positivity)] at second
  have hcard : (#(univ : Finset (Pattern sites)) : ℝ) = 2^sites := by
    simp [Pattern]
  have variance : (∑ x : Pattern sites, (likelihood r x - 1)^2) =
      2^sites * ((1 + r^2)^sites - 1) := by
    simp only [sub_sq, mul_one, one_pow, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, hcard, mean, second]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ))
    (fun x : Pattern sites => |likelihood r x - 1|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hcard, sq_abs, variance] at cs
  have pos : 0 ≤ (1 + r^2)^sites - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt pos, sq ((2 : ℝ)^sites), mul_assoc]
  exact cs

private theorem majority_sum (sites : ℕ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    2 * (∑ x ∈ majorityPatterns sites, likelihood r x) ≤
      (∑ x : Pattern sites, likelihood r x) + ∑ x : Pattern sites, |likelihood r x - 1| := by
  let e := (Equiv.refl (Fin sites)).arrowCongr Equiv.boolNot
  let mass (x : Pattern sites) := if sites < 2 * agreeCount x then likelihood r x else 0
  have nonneg (x : Pattern sites) : 0 ≤ likelihood r x := by
    apply prod_nonneg
    intro i _
    cases x i <;> simp [siteSign] <;> linarith
  have pair (x : Pattern sites) :
      2 * (mass x + mass (e x)) ≤ likelihood r x + likelihood r (e x) +
        (|likelihood r x - 1| + |likelihood r (e x) - 1|) := by
    have complement : agreeCount x + agreeCount (e x) = sites := by
      have h (i : Fin sites) : e x i = true ↔ ¬ x i = true := by
        change (!(x i)) = true ↔ _
        cases x i <;> decide
      unfold agreeCount
      simp only [h, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    unfold mass
    split_ifs
    · omega
    · linarith only [le_abs_self (likelihood r x - 1),
        neg_le_abs (likelihood r (e x) - 1)]
    · linarith only [neg_le_abs (likelihood r x - 1),
        le_abs_self (likelihood r (e x) - 1)]
    · simpa only [add_zero, mul_zero] using
        add_nonneg (add_nonneg (nonneg x) (nonneg (e x)))
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have h := sum_le_sum (s := univ) (fun x _ => pair x)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    e.sum_comp mass, e.sum_comp (likelihood r), e.sum_comp (fun x => |likelihood r x - 1|)] at h
  rw [majorityPatterns, sum_filter]
  unfold mass at h
  linarith only [h]

theorem pair_probability_upper (sites : ℕ) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    positiveProbability sites r ≤ upper sites r := by
  have hm := (likelihood_moments sites r).1
  rw [fairExpectation, div_eq_iff (by positivity), one_mul] at hm
  have h := majority_sum sites r hr₀ hr₁
  rw [hm] at h
  unfold positiveProbability upper
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h, fair_deviation sites r]

theorem conditional_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (t : Fin (exp.modelCount n)) (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2)
    (hcor : exp.correlationBound f) :
    exp.success n t sites ≤ min 1 (upper sites ((1 - 2 * f n) ^ exp.diameter n t)) := by
  have hbase₀ : 0 ≤ 1 - 2 * f n := by linarith
  have hbase₁ : 1 - 2 * f n ≤ 1 := by linarith
  have hpow := pow_le_pow_left₀ hbase₀ hbase₁ (exp.diameter n t)
  rw [one_pow] at hpow
  obtain ⟨hcor₀, hcor₁⟩ := hcor n t hf₀ hf₁
  refine le_min (exp.success_bounds n t sites).2 ?_
  calc
    exp.success n t sites ≤ positiveProbability sites (exp.correlation n t) :=
      exp.finite_required n t sites hs
    _ ≤ upper sites (exp.correlation n t) :=
      pair_probability_upper sites _ hcor₀ (hcor₁.trans hpow)
    _ ≤ upper sites ((1 - 2 * f n) ^ exp.diameter n t) := by
      have hsq := pow_le_pow_left₀ hcor₀ hcor₁ 2
      have hadd := add_le_add_right hsq 1
      have hpow' := pow_le_pow_left₀ (by positivity) hadd sites
      have hsqrt := Real.sqrt_le_sqrt (sub_le_sub_right hpow' 1)
      unfold upper
      linarith

private theorem long_diameter (p d : ℝ) (hp : 0 < p) (hp' : p < 1/2) (D : ℕ)
    (hd : d ≤ D) : ((1 - 2*p)^D)^2 ≤ Real.exp (-2 * rateExponent p * d) := by
  have hb : 0 < 1 - 2*p := by linarith
  have hrate : 0 ≤ rateExponent p := neg_nonneg.mpr (Real.log_nonpos hb.le (by linarith))
  calc
    _ = Real.exp (-2 * rateExponent p * D) := by
      rw [← Real.exp_log (show 0 < ((1 - 2*p)^D)^2 by positivity),
        Real.log_pow, Real.log_pow, rateExponent]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hd (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hrate))

theorem joint_probability_upper (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) :
    exp.jointSuccess n sites ≤ (1 + η) / 2 +
      (1 / 2) * Real.sqrt ((1 + Real.exp (-2 * rateExponent (f n) * d)) ^ sites - 1) := by
  have _ : d ∈ Set.Ici (0 : ℝ) ∧ η ∈ Set.Icc (0 : ℝ) 1 := ⟨hd, hη₀, hη₁⟩
  let B := 1/2 + (1/2) * Real.sqrt ((1 + Real.exp (-2 * rateExponent (f n) * d)) ^ sites - 1)
  have point (t : Fin (exp.modelCount n)) :
      exp.weight n t * exp.success n t sites ≤
        exp.weight n t * B + (if (exp.diameter n t : ℝ) < d then exp.weight n t else 0) / 2 := by
    by_cases h : (exp.diameter n t : ℝ) < d
    · rw [ite_eq_left h, show exp.weight n t * B + exp.weight n t / 2 =
        exp.weight n t * (B + 1/2) by ring]
      apply mul_le_mul_of_nonneg_left _ (exp.weight_nonneg n t)
      apply (exp.success_bounds n t sites).2.trans
      unfold B
      linarith only [Real.sqrt_nonneg ((1 + Real.exp (-2 * rateExponent (f n) * d)) ^ sites - 1)]
    · rw [ite_eq_right h, zero_div, add_zero]
      apply mul_le_mul_of_nonneg_left _ (exp.weight_nonneg n t)
      refine (conditional_upper exp f n sites t hs hf₀ hf₁ hcor).trans ((min_le_right _ _).trans ?_)
      have sq := long_diameter (f n) d hf₀ hf₁ _ (le_of_not_gt h)
      unfold upper B
      gcongr
  have h := sum_le_sum (s := univ) fun t _ => point t
  rw [sum_add_distrib, ← sum_mul, exp.weight_sum, one_mul, ← sum_div, ← sum_filter] at h
  unfold Experiment.jointSuccess
  unfold Experiment.shortMass at short
  unfold B at h
  linarith only [h, short]

theorem joint_sample_lower (exp : Experiment) (f : ℕ → ℝ) (n sites : ℕ)
    (hs : 0 < sites) (hf₀ : 0 < f n) (hf₁ : f n < 1 / 2) (hcor : exp.correlationBound f)
    (d η ε : ℝ) (hd : 0 ≤ d) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (short : exp.shortMass n d ≤ η) (hgap : η < 1 - 2 * ε)
    (hconfidence : 1 - ε ≤ exp.jointSuccess n sites) :
    Real.exp (2 * rateExponent (f n) * d) * Real.log (1 + (1 - 2 * ε - η) ^ 2) ≤ (sites : ℝ) := by
  have bound := joint_probability_upper exp f n sites hs hf₀ hf₁ hcor d η hd hη₀ hη₁ short
  let x := Real.exp (-2 * rateExponent (f n) * d)
  have hx : 0 < x := Real.exp_pos _
  have le : 1 - 2*ε - η ≤ Real.sqrt ((1+x)^sites - 1) := by
    unfold x
    linarith only [bound, hconfidence]
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr hgap.le) le 2
  rw [Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right hx.le)))] at sq
  have log := Real.log_le_log (by positivity)
    (show 1 + (1 - 2*ε - η)^2 ≤ (1+x)^sites by linarith only [sq])
  rw [Real.log_pow] at log
  have hlog : Real.log (1+x) ≤ x := by
    simpa using Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)
  have lim := log.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg sites))
  rw [show 2 * rateExponent (f n) * d = -(-2 * rateExponent (f n) * d) by ring, Real.exp_neg]
  exact (inv_mul_le_iff₀ hx).mpr (by rwa [mul_comm x])

end RandomTreeDistance
