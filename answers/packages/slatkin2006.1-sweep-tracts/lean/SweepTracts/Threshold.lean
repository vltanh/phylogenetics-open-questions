module

public import SweepTracts.ThresholdDefs
public import SweepTracts.Covariance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

open Polynomial

/-- `prop:profile` Marginal agreement polynomial and endpoint values. -/
theorem profile_polynomial (w : I → A → ℝ) (C : (I → A) → Bool)
    (ν : (I → A) → ℝ) (hν : ∑ x, ν x = 1) (d : ℝ) :
    (linkage w C ν).eval (Real.exp (-d)) = mean ν (future w (score C) d) ∧
    (linkage w C ν).eval 0 = mean (productLaw w) (score C) ∧
    (linkage w C ν).eval 1 = mean ν (score C) := by
  have he (t : ℝ) : (linkage w C ν).eval t =
      ∑ x, ∑ J : Finset I, ν x * level w (score C) J x * t^J.card := by
    simp [linkage, eval_finsetSum]
  simp only [he]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [reset_expansion, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Real.exp_natCast_mul, mul_neg, neg_mul]
    ring
  · have hs (x : I → A) : ∑ J : Finset I, ν x * level w (score C) J x * (0:ℝ)^J.card =
        ν x * mean (productLaw w) (score C) := by
      rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
      · simp [level_mean]
      · intro J _ hJ
        have hne := Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hJ)
        simp [zero_pow hne]
    simp_rw [hs, ← Finset.sum_mul, hν, one_mul]
  · simp [← Finset.mul_sum, level_sum, mean]

theorem finite_thresholds (P : Polynomial ℝ) (b : ℝ) (h₀ : P.eval 0 < b) (h₁ : b < P.eval 1) :
    {t ∈ Set.Ioo (0:ℝ) 1 | P.eval t = b}.Finite ∧
    {t ∈ Set.Ioo (0:ℝ) 1 | P.eval t = b}.Nonempty := by
  have hn : P - Polynomial.C b ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, eval_C] at h₀
    exact lt_irrefl b h₀
  constructor
  · refine (Polynomial.finite_setOfPred_isRoot hn).subset ?_
    intro x hx
    exact (eval_sub _ _ _).trans (by rw [hx.2, eval_C, sub_self])
  obtain ⟨x, h, he⟩ := intermediate_value_Icc zero_le_one P.continuous.continuousOn
    (show b ∈ Set.Icc (P.eval 0) (P.eval 1) from ⟨h₀.le, h₁.le⟩)
  change P.eval x = b at he
  refine ⟨x, ⟨h.1.lt_of_ne ?_, h.2.lt_of_ne ?_⟩, he⟩
  · exact fun e => h₀.ne ((congrArg (fun c => P.eval c) e).trans he)
  · exact fun e => h₁.ne (he.symm.trans (congrArg (fun c => P.eval c) e))

section General

variable {S : Type*} [Fintype S]

theorem centered_mean (π : S → ℝ) (C : S → Bool) (p : ℝ)
    (hπ : ∑ x, π x = 1) (hp : mean π (score C) = p) :
    mean π (centered C p) = 0 := by
  change (∑ x, π x * (score C x - p)) = _
  unfold mean at hp
  simp_rw [mul_sub, Finset.sum_sub_distrib, hp, ← Finset.sum_mul, hπ, one_mul, sub_self]

private theorem avg_preserved (π : S → ℝ) (K : S → S → ℝ) (f : S → ℝ)
    (hr : reversible π K) (hk : ∀ x, ∑ y, K x y = 1) :
    (∑ x, π x * ∑ y, K x y * f y) = mean π f := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hr.2.2 _ y, ← Finset.sum_mul, ← Finset.mul_sum, hk, mul_one]

/-- `prop:profile` Conditional gain from the neutral covariance. -/
theorem conditional_profile (π : S → ℝ) (K : S → S → ℝ) (C : S → Bool) (p : ℝ)
    (hπ : ∑ x, π x = 1) (hp : mean π (score C) = p) (hp₀ : 0 < p)
    (hr : reversible π K) (hk : ∀ x, ∑ y, K x y = 1) :
    p * (mean (conditioned π C p) (fun x => ∑ y, K x y * score C y) - p) =
      ∑ x, π x * centered C p x * ∑ y, K x y * centered C p y := by
  let f := centered C p
  have h0 := centered_mean π C p hπ hp
  have hx (x : S) : ∑ y, K x y * f y = (∑ y, K x y * score C y) - p := by
    change ∑ y, K x y * (score C y - p) = _
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hk, one_mul]
  calc
    _ = ∑ x, π x * score C x * ∑ y, K x y * f y := by
      simp_rw [hx, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      change _ = _ - mean π (score C) * p
      rw [hp]
      unfold mean conditioned
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => by field_simp
    _ = _ := by
      have ht := avg_preserved π K f hr hk
      have hz : (∑ x, π x * ∑ y, K x y * f y) = 0 := ht.trans h0
      conv_lhs => rw [← sub_zero (∑ x, _), ← mul_zero p, ← hz]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      change _ = π x * (score C x - p) * ∑ y, K x y * f y
      ring

end General

theorem neutral_strict (w : I → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p : ℝ) (hp : mean (productLaw w) (score C) = p)
    (h₀ : 0 < p) (h₁ : p < 1) :
    StrictAnti (neutralCov (productLaw w) C p (future w (centered C p))) := by
  let u (J : Finset I) := ∑ x, productLaw w x * (level w (centered C p) J x)^2
  have hπ := product_mass w hw₁
  have hu (J) : 0 ≤ u J := Finset.sum_nonneg fun x _ =>
    mul_nonneg (Finset.prod_nonneg (fun i _ => hw i _)) (sq_nonneg _)
  have he : u ∅ = 0 := by
    simp [u, level_mean, centered_mean _ _ _ hπ hp]
  have hv : ∑ J, u J = p * (1-p) := by
    have hz := covariance_series w hw₁ C p 0
    simp only [mul_zero, Real.exp_zero, one_mul, neutralCov, reset_zero] at hz
    refine hz.symm.trans ?_
    have eq (x : I → A) : productLaw w x * centered C p x * centered C p x =
        productLaw w x * score C x * (1-2*p) + productLaw w x * p^2 := by
      unfold centered score
      split <;> ring
    unfold mean at hp
    simp_rw [eq, Finset.sum_add_distrib, ← Finset.sum_mul, hπ, hp]
    ring
  have hex : ∃ J, 0 < u J := by
    by_contra! hh
    have hzero : ∑ J, u J = 0 := Finset.sum_eq_zero fun J _ => le_antisymm (hh J) (hu J)
    exact (mul_pos h₀ (sub_pos.mpr h₁)).ne' (hv.symm.trans hzero)
  obtain ⟨J, hJ⟩ := hex
  have hj : 0 < (J.card:ℝ) := by
    by_contra! h
    have hnil : J = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast
      (le_antisymm h (Nat.cast_nonneg J.card)))
    exact hJ.ne' (hnil ▸ he)
  intro s t hs
  rw [covariance_series w hw₁, covariance_series w hw₁]
  apply Finset.sum_lt_sum
  · exact fun j _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hs.le (neg_nonpos.mpr (Nat.cast_nonneg j.card)))) (hu j)
  · exact ⟨J, Finset.mem_univ J, mul_lt_mul_of_pos_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hs (neg_lt_zero.mpr hj))) hJ⟩

/-- `prop:profile` Uniqueness of the neutral crossing. -/
theorem neutral_threshold (w : I → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (C : (I → A) → Bool) (p b : ℝ) (hp : mean (productLaw w) (score C) = p)
    (h₀ : 0 < p) (hb : p < b) (hb' : b < 1) :
    ∃! d : ℝ, 0 < d ∧ mean (conditioned (productLaw w) C p) (future w (score C) d) = b := by
  let ν := conditioned (productLaw w) C p
  have hn : ∑ x, ν x = 1 := by
    unfold mean at hp
    simp [ν, conditioned, ← Finset.sum_div, hp, h₀.ne']
  have h₁ : mean ν (score C) = 1 := by
    rw [← hn]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold ν conditioned score
    split <;> simp
  obtain ⟨_, ha, hz⟩ := profile_polynomial w C ν hn 0
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := (finite_thresholds (linkage w C ν) b
    (by rwa [ha, hp]) (by rwa [hz, h₁])).2
  have hd : 0 < -Real.log t := neg_pos.mpr (Real.log_neg ht ht')
  have hd' := (profile_polynomial w C ν hn (-Real.log t)).1
  rw [neg_neg, Real.exp_log ht, he] at hd'
  refine ⟨-Real.log t, ⟨hd, hd'.symm⟩, ?_⟩
  intro d h
  have hx (r : ℝ) (hr : 0 ≤ r) :
      p * (mean ν (future w (score C) r) - p) =
      neutralCov (productLaw w) C p (future w (centered C p)) r :=
    conditional_profile _ _ C p (product_mass w hw₁) hp h₀ (reset_reversible w hw r hr)
      (reset_mass w hw₁ r)
  apply (neutral_strict w hw hw₁ C p hp h₀ (hb.trans hb')).injective
  rw [← hx d h.1.le, ← hx _ hd.le, ← hd', show mean ν (future w (score C) d) = b from h.2]

end SweepTracts
