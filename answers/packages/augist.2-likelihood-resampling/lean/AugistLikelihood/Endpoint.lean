module

public import AugistLikelihood.Counts

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

private lemma row_finite (i : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ((∀ j ≤ i, 0 ≤ countMass (Real.exp (-t)) i j) ∧
      (∑ j ∈ range (i+1), countMass (Real.exp (-t)) i j) = 1) := by
  induction i generalizing t with
  | zero =>
    simp [countDiagonal, pairs]
  | succ i ih =>
    constructor
    · intro j hj
      rcases hj.eq_or_lt with rfl | hlt
      · rw [countDiagonal]
        positivity
      rw [countRecursion i j t ht (Nat.le_of_lt_succ hlt)]
      refine intervalIntegral.integral_nonneg ht fun u hu =>
        mul_nonneg (by positivity) ((ih (t-u) (sub_nonneg.mpr hu.2)).1 j (Nat.le_of_lt_succ hlt))
    rw [sum_range_succ, countDiagonal, ← Real.exp_natCast_mul, mul_neg, ← neg_mul]
    let r : ℝ := pairs (i+1)
    let f : ℕ → ℝ → ℝ := fun j u =>
      r * Real.exp (-r*u) * countMass (Real.exp (-(t-u))) i j
    have h : (∑ j ∈ range (i+1), countMass (Real.exp (-t)) (i+1) j) =
        ∫ u in 0..t, r * Real.exp (-r*u) := by
      calc
        _ = ∑ j ∈ range (i+1), (∫ u in 0..t, f j u) := sum_congr rfl fun j hj =>
          countRecursion i j t ht (Nat.le_of_lt_succ (mem_range.mp hj))
        _ = ∫ u in 0..t, ∑ j ∈ range (i+1), f j u :=
          (intervalIntegral.integral_finsetSum fun j _ => interval_density r t (countTerms i j)).symm
        _ = _ := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le ht] at hu
          simp only [f, ← mul_sum, (ih (t-u) (sub_nonneg.mpr hu.2)).2, mul_one]
    rw [h]
    have hd : ∀ x : ℝ, HasDerivAt (fun u : ℝ => -Real.exp (-r*u)) (r*Real.exp (-r*x)) x := by
      intro x
      convert ((hasDerivAt_id' x).const_mul (-r)).exp.neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => -Real.exp (-r*u))
      (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [r]

/-- `thm:stochastic` Each count row is a probability law, including both retention endpoints. -/
theorem countStochastic (i : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    (∀ j ≤ i, 0 ≤ countMass x i j) ∧
      (∑ j ∈ range (i+1), countMass x i j) = 1 := by
  let good := {y : ℝ | (∀ j ≤ i, 0 ≤ countMass y i j) ∧
      (∑ j ∈ range (i+1), countMass y i j) = 1}
  have hc : IsClosed good := by
    change IsClosed ({y : ℝ | ∀ j ≤ i, 0 ≤ countMass y i j} ∩
      {y : ℝ | (∑ j ∈ range (i+1), countMass y i j) = 1})
    refine IsClosed.inter ?_ (isClosed_eq ?_ continuous_const)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const (eval_continuous (countTerms i j))
    · exact continuous_finsetSum _ fun j _ => eval_continuous (countTerms i j)
  have hs : Set.Ioc (0:ℝ) 1 ⊆ good := by
    intro y hy
    have h := row_finite i (-Real.log y) (neg_nonneg.mpr ((Real.log_nonpos_iff hy.1.le).mpr hy.2))
    rw [neg_neg, Real.exp_log hy.1] at h
    exact h
  rw [← closure_Ioc zero_ne_one] at hx
  exact closure_minimal hs hc hx

private lemma vanish_zero (ts : Terms) (h : ∀ d c, (d,c) ∈ ts → 0 < d) :
    evalTerms 0 ts = 0 := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    obtain ⟨d,c⟩ := p
    rw [evalTerms, zero_pow (h d c (by simp)).ne',
      ih (fun e k he => h e k (List.mem_cons_of_mem _ he))]
    ring

/-- `thm:rootcount` Every nonempty configuration leaves a single lineage at zero retention. -/
theorem rootCount (i j : ℕ) (hi : 0 < i) :
    countMass 0 i j = if j = 1 then 1 else 0 := by
  have off : ∀ k, k ≠ 1 → countMass 0 i k = 0 := by
    intro k hk
    by_cases hz : k = 0
    · subst k
      cases i with
      | zero => omega
      | succ i => simp [countMass, countTerms, evalTerms]
    apply vanish_zero
    exact fun d c hm => lt_of_lt_of_le (Nat.choose_pos (show 2 ≤ k by omega))
      (termBounds i k d c hm).1
  by_cases hj : j = 1
  · subst j
    have hs := (countStochastic i 0 ⟨le_rfl,zero_le_one⟩).2
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega)) (fun k _ h => off k h)] at hs
    simpa using hs
  simp [hj, off j hj]

end AugistLikelihood
