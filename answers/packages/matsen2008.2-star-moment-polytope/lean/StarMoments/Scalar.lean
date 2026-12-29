module

public import StarMoments.RadialDefs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
open scoped Classical BigOperators
open PowerSeries
namespace StarMoments

private def deltaSeries : PowerSeries ℝ := exp ℝ * exp ℝ - 1

private def slopeSeries : PowerSeries ℝ := mk fun n => coeff (n+1) deltaSeries

/-- The formal series `X coth X`, with the common factor `X` cancelled. -/
private def cothSeries : PowerSeries ℝ := (deltaSeries + 2) * slopeSeries⁻¹

private def cothTail : PowerSeries ℝ := cothSeries - 1

private theorem delta_zero : constantCoeff deltaSeries = 0 := by
  simp [deltaSeries]

private theorem slope_zero : constantCoeff slopeSeries = 2 := by
  rw [← coeff_zero_eq_constantCoeff_apply, slopeSeries, coeff_mk]
  norm_num [deltaSeries, coeff_one_mul, coeff_exp]

private theorem delta_ne : deltaSeries ≠ 0 := by
  intro h
  have e := slope_zero
  simp [slopeSeries, h, ← coeff_zero_eq_constantCoeff_apply] at e

private theorem coth_zero : coeff 0 cothTail = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, cothTail, cothSeries]
  rw [show (2 : PowerSeries ℝ) = 1 + 1 by norm_num]
  simp only [map_sub, map_mul, map_add, map_one, constantCoeff_inv, delta_zero, slope_zero]
  norm_num

private theorem coth_eq :
    deltaSeries * cothSeries = X * (deltaSeries + 2) := by
  have h : deltaSeries = X * slopeSeries := by
    simpa only [delta_zero, map_zero, sub_zero, slopeSeries]
      using sub_const_eq_X_mul_shift deltaSeries
  calc
    _ = X * (deltaSeries + 2) * (slopeSeries * slopeSeries⁻¹) := by
      unfold cothSeries
      rw [h]
      ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ (by rw [slope_zero]; norm_num), mul_one]

private theorem delta_derivative :
    derivative deltaSeries = 2 * deltaSeries + 2 := by
  unfold deltaSeries
  rw [map_sub, Derivation.leibniz, derivative_exp, derivative_one]
  simp only [smul_eq_mul]
  ring

private theorem coth_riccati :
    X * derivative cothTail + cothTail + cothTail * cothTail = X^2 := by
  have h := congrArg derivative coth_eq
  simp only [Derivation.leibniz, smul_eq_mul, delta_derivative, map_add, derivative_X,
    show derivative (2 : PowerSeries ℝ) = 0 by
      rw [show (2 : PowerSeries ℝ) = 1 + 1 by norm_num, map_add, derivative_one, add_zero]] at h
  apply mul_left_cancel₀ delta_ne
  rw [cothTail, map_sub, derivative_one]
  linear_combination X * h + (cothSeries - X - 1) * coth_eq

private theorem tail_recurrence (n : ℕ) :
    ((n:ℝ) + 1) * coeff n cothTail +
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 cothTail * coeff p.2 cothTail =
        if n = 2 then 1 else 0 := by
  have he := congrArg (coeff n) coth_riccati
  rw [map_add, map_add, coeff_mul n cothTail, coeff_X_pow] at he
  have hd : coeff n (X * derivative cothTail) = (n:ℝ) * coeff n cothTail := by
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
      ring
  rw [hd] at he
  linarith

private def TailSign (n : ℕ) (x : ℝ) : Prop :=
  (n % 2 = 1 → x = 0) ∧ (n % 4 = 2 → 0 < x) ∧ (n % 4 = 0 → 0 < n → x < 0)

private theorem tail_term {n : ℕ}
    (ih : ∀ k < n, TailSign k (coeff k cothTail))
    (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n) :
    (n % 2 = 1 → coeff p.1 cothTail * coeff p.2 cothTail = 0) ∧
    (n % 4 = 0 → 0 ≤ coeff p.1 cothTail * coeff p.2 cothTail) ∧
    (n % 4 = 2 → coeff p.1 cothTail * coeff p.2 cothTail ≤ 0) := by
  rw [Finset.mem_antidiagonal] at hp
  by_cases ha : p.1 = 0
  · simp [ha, coth_zero]
  by_cases hb : p.2 = 0
  · simp [hb, coth_zero]
  obtain ⟨io, ip, ineg⟩ := ih p.1 (by omega)
  obtain ⟨jo, jp, jneg⟩ := ih p.2 (by omega)
  by_cases hi : p.1 % 2 = 1
  · simp [io hi]
  by_cases hj : p.2 % 2 = 1
  · simp [jo hj]
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    by_cases he : p.1 % 4 = 2
    · exact (mul_pos (ip he) (jp (by omega))).le
    exact mul_nonneg_of_nonpos_of_nonpos (ineg (by omega) (by omega)).le
      (jneg (by omega) (by omega)).le
  intro h
  by_cases he : p.1 % 4 = 2
  · exact mul_nonpos_of_nonneg_of_nonpos (ip he).le (jneg (by omega) (by omega)).le
  exact mul_nonpos_of_nonpos_of_nonneg (ineg (by omega) (by omega)).le (jp (by omega)).le

private theorem tail_sign (n : ℕ) : TailSign n (coeff n cothTail) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := tail_recurrence n
    have hn : 0 < (n:ℝ) + 1 := by positivity
    have hm := tail_term ih
    refine ⟨?_, ?_, ?_⟩
    · intro ho
      rw [Finset.sum_eq_zero (fun p hp => (hm p hp).1 ho), add_zero,
        ite_eq_right (by omega : n ≠ 2)] at h
      exact (mul_eq_zero.mp h).resolve_left hn.ne'
    · intro hr
      apply (mul_pos_iff_of_pos_left hn).mp
      by_cases he : n = 2
      · rw [ite_eq_left he] at h
        have hs := Finset.sum_nonpos (fun p hp => (hm p hp).2.2 hr)
        linarith
      rw [ite_eq_right he] at h
      have hs := Finset.sum_neg' (fun p hp => (hm p hp).2.2 hr)
        ⟨(2,n-2), Finset.mem_antidiagonal.mpr (by dsimp; omega),
          mul_neg_of_pos_of_neg ((ih 2 (by omega)).2.1 rfl)
            ((ih (n-2) (by omega)).2.2 (by omega) (by omega))⟩
      linarith
    intro hr hn'
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [mul_zero]
    rw [ite_eq_right (by omega : n ≠ 2)] at h
    have hs := Finset.sum_pos' (fun p hp => (hm p hp).2.1 hr)
      ⟨(2,n-2), Finset.mem_antidiagonal.mpr (by dsimp; omega),
        mul_pos ((ih 2 (by omega)).2.1 rfl) ((ih (n-2) (by omega)).2.1 (by omega))⟩
    linarith

/-- Negating the terms of `X coth X - 1` in degrees divisible by four gives
positive coefficients in exactly the positive multiples of four. -/
private def fourthMask : PowerSeries ℝ :=
  mk fun n => if n % 4 = 0 then -coeff n cothTail else 0

private def fourthInverse : PowerSeries ℝ := (1 - fourthMask)⁻¹

private theorem mask_zero : coeff 0 fourthMask = 0 := by
  rw [fourthMask, coeff_mk, coth_zero]
  simp

private theorem mask_coeff (n : ℕ) :
    0 ≤ coeff n fourthMask ∧
    (n % 4 ≠ 0 → coeff n fourthMask = 0) ∧
    (n % 4 = 0 → 0 < n → 0 < coeff n fourthMask) := by
  by_cases he : n = 0
  · simp [he, mask_zero]
  rw [fourthMask, coeff_mk]
  split
  · rename_i h
    have hn := (tail_sign n).2.2 h (by omega)
    simp [h, hn, hn.le]
  · rename_i h
    simp [h]

private theorem fourth_mul : (1 - fourthMask) * fourthInverse = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, mask_zero, sub_zero]
  exact one_ne_zero

private theorem fourth_zero : coeff 0 fourthInverse = 1 := by
  have h := congrArg constantCoeff fourth_mul
  rw [map_mul, map_sub, map_one, ← coeff_zero_eq_constantCoeff_apply, mask_zero,
    sub_zero, one_mul] at h
  rwa [coeff_zero_eq_constantCoeff_apply]

private theorem fourth_sign (n : ℕ) :
    0 ≤ coeff n fourthInverse ∧
    (n % 4 = 0 → 0 < coeff n fourthInverse) ∧
    (n % 4 ≠ 0 → coeff n fourthInverse = 0) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · simp [h, fourth_zero]
    have hm : fourthInverse = 1 + fourthMask * fourthInverse := by
      apply sub_eq_iff_eq_add.mp
      simpa only [sub_mul, one_mul] using fourth_mul
    have he := congrArg (coeff n) hm
    rw [map_add, coeff_one, ite_eq_right h, zero_add, coeff_mul] at he
    have ht (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n) :
        0 ≤ coeff p.1 fourthMask * coeff p.2 fourthInverse := by
      rw [Finset.mem_antidiagonal] at hp
      by_cases hi : p.1 = 0
      · simp [hi, mask_zero]
      exact mul_nonneg (mask_coeff _).1 (ih p.2 (by omega)).1
    rw [he]
    refine ⟨Finset.sum_nonneg ht, ?_, ?_⟩
    · intro hr
      exact Finset.sum_pos' ht ⟨(n,0), Finset.mem_antidiagonal.mpr (by simp),
        mul_pos ((mask_coeff n).2.2 hr (by omega)) (by simp [fourth_zero])⟩
    intro hr
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hi : p.1 = 0
    · simp [hi, mask_zero]
    by_cases he : p.1 % 4 = 0
    · rw [(ih p.2 (by omega)).2.2 (by omega), mul_zero]
    rw [(mask_coeff _).2.1 he, zero_mul]

private def residual : PowerSeries ℝ := cothTail + fourthMask + X

/-- Exponential generating series of the scalar weights. -/
private def scalarSeries : PowerSeries ℝ := (cothSeries + X) * fourthInverse

private theorem residual_sign (n : ℕ) :
    0 ≤ coeff n residual ∧
    (n % 4 = 0 ∨ n % 4 = 3 → coeff n residual = 0) ∧
    (n = 1 ∨ n = 2 → 0 < coeff n residual) := by
  rw [residual, map_add, map_add, fourthMask, coeff_mk, coeff_X]
  by_cases h : n % 4 = 0
  · simp [h, show n ≠ 1 by omega, show n ≠ 2 by omega]
  rw [ite_eq_right h, add_zero]
  by_cases h₂ : n % 4 = 2
  · have hp := (tail_sign n).2.1 h₂
    simp [h₂, show n ≠ 1 by omega, hp, hp.le]
  rw [(tail_sign n).1 (by omega), zero_add]
  split <;> simp_all
  omega

private theorem scalar_expand : scalarSeries = 1 + residual * fourthInverse := by
  unfold scalarSeries residual cothTail
  linear_combination fourth_mul

private theorem scalar_zero : coeff 0 scalarSeries = 1 := by
  have hr := (residual_sign 0).2.1 (Or.inl rfl)
  rw [scalar_expand, map_add, coeff_zero_one, coeff_zero_eq_constantCoeff_apply,
    map_mul, ← coeff_zero_eq_constantCoeff_apply, hr, zero_mul, add_zero]

private theorem scalar_nonneg (n : ℕ) : 0 ≤ coeff n scalarSeries := by
  rw [scalar_expand, map_add, coeff_one, coeff_mul]
  exact add_nonneg (by split <;> norm_num) (Finset.sum_nonneg
    (fun p _ => mul_nonneg (residual_sign p.1).1 (fourth_sign p.2).1))

private theorem scalar_vanish (n : ℕ) (hn : n ≠ 0) (hr : n % 4 = 0 ∨ n % 4 = 3) :
    coeff n scalarSeries = 0 := by
  rw [scalar_expand, map_add, coeff_one, ite_eq_right hn, zero_add, coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  by_cases he : p.2 % 4 = 0
  · rw [(residual_sign p.1).2.1 (by omega), zero_mul]
  rw [(fourth_sign p.2).2.2 he, mul_zero]

private theorem scalar_pos (j i : ℕ) (hi : i = 1 ∨ i = 2) :
    0 < coeff (4*j+i) scalarSeries := by
  rw [scalar_expand, map_add, coeff_one, ite_eq_right (by omega : 4*j+i ≠ 0),
    zero_add, coeff_mul]
  exact Finset.sum_pos'
    (fun p _ => mul_nonneg (residual_sign p.1).1 (fourth_sign p.2).1)
    ⟨(i,4*j), Finset.mem_antidiagonal.mpr (add_comm _ _),
      mul_pos ((residual_sign i).2.2 hi) ((fourth_sign (4*j)).2.1 (by omega))⟩

private theorem even_series (f : PowerSeries ℝ)
    (h : ∀ n, n % 2 = 1 → coeff n f = 0) : evalNegHom f = f := by
  ext n
  rw [evalNegHom, coeff_rescale]
  by_cases he : Even n
  · rw [he.neg_one_pow, one_mul]
  rw [h n (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)), mul_zero]

private theorem coth_even : evalNegHom cothSeries = cothSeries := by
  apply even_series
  intro n hn
  have h := (tail_sign n).1 hn
  rwa [cothTail, map_sub, coeff_one, ite_eq_right (by omega : n ≠ 0), sub_zero] at h

private theorem fourth_even : evalNegHom fourthInverse = fourthInverse :=
  even_series _ fun n hn => (fourth_sign n).2.2 (by omega)

private theorem reflected_series :
    evalNegHom scalarSeries * exp ℝ = scalarSeries * evalNegHom (exp ℝ) := by
  have h : (cothSeries - X) * (exp ℝ * exp ℝ) = cothSeries + X := by
    have h' := coth_eq
    unfold deltaSeries at h'
    linear_combination h'
  rw [scalarSeries, map_mul, map_add, evalNegHom_X, fourth_even, coth_even, ← sub_eq_add_neg]
  calc
    _ = (cothSeries - X) * (exp ℝ * exp ℝ) * fourthInverse * evalNegHom (exp ℝ) := by
      linear_combination -((cothSeries - X) * fourthInverse * exp ℝ) *
        (exp_mul_exp_neg_eq_one (A := ℝ))
    _ = _ := by rw [h]

private theorem reflected_zero (t : ℕ) (ht : ¬ Even t) :
    coeff t (evalNegHom scalarSeries * exp ℝ) = 0 := by
  have h : evalNegHom (evalNegHom scalarSeries * exp ℝ) = evalNegHom scalarSeries * exp ℝ := by
    rw [map_mul, reflected_series]
    simp [evalNegHom, rescale_rescale]
  have he := congrArg (coeff t) h
  rw [evalNegHom, coeff_rescale, (Nat.not_even_iff_odd.mp ht).neg_one_pow] at he
  change (-1:ℝ) * coeff t (evalNegHom scalarSeries * exp ℝ) =
    coeff t (evalNegHom scalarSeries * exp ℝ) at he
  linarith

private theorem scalar_moment (t : ℕ) (ht : ¬ Even t) :
    (∑ i ∈ Finset.range (t+1), (-1:ℝ)^i * (t.choose i : ℝ) *
      ((i.factorial:ℝ) * coeff i scalarSeries)) = 0 := by
  have h := reflected_zero t ht
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (evalNegHom scalarSeries) * coeff j (exp ℝ))] at h
  calc
    _ = (t.factorial:ℝ) * (∑ i ∈ Finset.range (t+1),
        coeff i (evalNegHom scalarSeries) * coeff (t-i) (exp ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have he : (t.choose i:ℝ) * (i.factorial:ℝ) * ((t-i).factorial:ℝ) = (t.factorial:ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.mp hi)
      rw [evalNegHom, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, ← he]
      have hn : ((t-i).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t-i)
      field_simp
    _ = 0 := by rw [h, mul_zero]

/-- `lem:scalar` A formal exponential series gives nonnegative weights with alternating zeros and vanishing odd binomial sums. -/
theorem oscillating_scalar : ∃ p, oscillating p := by
  refine ⟨fun i => (i.factorial:ℝ) * coeff i scalarSeries, ?_, ?_, ?_, ?_, ?_, ?_, scalar_moment⟩
  · simp only [scalar_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  · intro k
    exact mul_nonneg (Nat.cast_nonneg _) (scalar_nonneg k)
  · intro j
    simp only [scalar_vanish (4*j+4) (by omega) (by omega), mul_zero]
  · intro j
    simp only [scalar_vanish (4*j+3) (by omega) (by omega), mul_zero]
  · intro j
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (scalar_pos j 1 (Or.inl rfl))
  · intro j
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (scalar_pos j 2 (Or.inr rfl))

end StarMoments
