import EstimatedGenes.Defs

namespace EstimatedGenes

open Finset

theorem event_prob_le_one {Ω : Type*} (P : EventProbability Ω) (A : Set Ω) :
    P.prob A ≤ 1 := by
  simpa [P.univ] using P.mono (Set.subset_univ A)

theorem finite_union_bound {ι Ω : Type*} [DecidableEq ι]
    (P : EventProbability Ω) (I : Finset ι) (A : ι → Set Ω) :
    P.prob {ω | ∃ i ∈ I, ω ∈ A i} ≤ ∑ i ∈ I, P.prob (A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [P.empty]
  | @insert i I hi ih =>
      have hset : {ω | ∃ j ∈ insert i I, ω ∈ A j} =
          A i ∪ {ω | ∃ j ∈ I, ω ∈ A j} := by
        ext ω
        simp only [Set.mem_setOf_eq, mem_insert, Set.mem_union]
        aesop
      rw [hset, sum_insert hi]
      exact (P.union_le _ _).trans (add_le_add_right ih _)

/-- The event split behind Lemma 3. -/
theorem clipped_clock_event_split (s t y : ℝ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (h : clippedClock s t ≤ y) :
    t ≤ Real.exp s * y ∨ (1 < t ∧ Real.exp (-s * t) ≤ y) := by
  by_cases hsmall : t ≤ 1
  · left
    have hexp : Real.exp (-s) ≤ Real.exp (-s * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hlower : t * Real.exp (-s) ≤ clippedClock s t := by
      dsimp [clippedClock]
      rw [min_eq_left hsmall]
      exact mul_le_mul_of_nonneg_left hexp ht
    have hmul := mul_le_mul_of_nonneg_right (hlower.trans h) (Real.exp_pos s).le
    have hcancel : Real.exp (-s) * Real.exp s = 1 := by
      rw [← Real.exp_add]
      simp
    rw [mul_assoc, hcancel, mul_one, mul_comm y] at hmul
    exact hmul
  · right
    have hlarge : 1 < t := lt_of_not_ge hsmall
    refine ⟨hlarge, ?_⟩
    simpa [clippedClock, min_eq_right hlarge.le] using h

/-- Lemma 3, using only the exact tails that define an exponential marginal.
No small-ball estimate is assumed. -/
theorem exponential_clipped_smallball {Ω : Type*} (P : EventProbability Ω)
    (E : Ω → ℝ) (rate s α : ℝ) (hExp : ExponentialMarginal P E rate)
    (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1) (hαs : α * s ≤ rate)
    (y : ℝ) (hy : 0 < y) :
    P.prob {ω | clippedClock s (E ω) ≤ y} ≤
      (rate * Real.exp s + 1) * y ^ α := by
  have hc : 0 ≤ rate * Real.exp s := mul_nonneg hExp.rate_pos.le (Real.exp_pos _).le
  by_cases hy1 : y ≤ 1
  · let a := Real.exp s * y
    let d := -Real.log y / s
    have ha : 0 ≤ a := mul_nonneg (Real.exp_pos _).le hy.le
    have hd : 0 ≤ d := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hy.le hy1)) hs.le
    have hset : {ω | clippedClock s (E ω) ≤ y} ⊆
        {ω | E ω ≤ a} ∪ {ω | d ≤ E ω} := by
      intro ω hω
      by_cases he0 : 0 ≤ E ω
      · rcases clipped_clock_event_split s (E ω) y hs.le he0 hω with h | h
        · exact Or.inl h
        · right
          have hl := Real.log_le_log (Real.exp_pos (-s * E ω)) h.2
          rw [Real.log_exp] at hl
          dsimp [d]
          apply (div_le_iff₀ hs).2
          nlinarith
      · left
        exact (le_of_lt (lt_of_not_ge he0)).trans ha
    have hlo : P.prob {ω | E ω ≤ a} ≤ rate * a := by
      rw [hExp.lower_tail a ha]
      have h := Real.add_one_le_exp (-rate * a)
      linarith
    have hhi : P.prob {ω | d ≤ E ω} = y ^ (rate / s) := by
      rw [hExp.upper_tail d hd, Real.rpow_def_of_pos hy]
      congr 1
      dsimp [d]
      ring
    have hexp : α ≤ rate / s := (le_div_iff₀ hs).2 hαs
    have hpow := Real.rpow_le_rpow_of_exponent_ge hy hy1 hexp
    have hyalpha : y ≤ y ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hy hy1 hα1
    calc
      P.prob {ω | clippedClock s (E ω) ≤ y}
          ≤ P.prob ({ω | E ω ≤ a} ∪ {ω | d ≤ E ω}) := P.mono hset
      _ ≤ P.prob {ω | E ω ≤ a} + P.prob {ω | d ≤ E ω} := P.union_le _ _
      _ ≤ rate * a + y ^ (rate / s) := by rw [hhi]; exact add_le_add_left hlo _
      _ ≤ (rate * Real.exp s + 1) * y ^ α := by
        have hmul := mul_le_mul_of_nonneg_left hyalpha hc
        dsimp [a]
        nlinarith
  · have hylarge : 1 ≤ y := (lt_of_not_ge hy1).le
    have hpow : 1 ≤ y ^ α := Real.one_le_rpow hylarge hα.le
    have hp := event_prob_le_one P {ω | clippedClock s (E ω) ≤ y}
    have hpos : 0 ≤ y ^ α := (Real.rpow_pos_of_pos hy α).le
    nlinarith

theorem exp_rescale (a b x : ℝ) :
    a * Real.exp (-b) ≤ x ↔ a ≤ x * Real.exp b := by
  have hcancel : Real.exp (-b) * Real.exp b = 1 := by rw [← Real.exp_add]; simp
  have hcancel' : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add]; simp
  constructor
  · intro h
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos b).le
    simpa [mul_assoc, hcancel] using hh
  · intro h
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b)).le
    simpa [mul_assoc, hcancel'] using hh

theorem clock_event_rescale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (i : ι) (H s x : ℝ) :
    (min (E i) 1 * Real.exp (-s * (H + ∑ j, E j)) ≤ x) ↔
      clippedClock s (E i) ≤
        (x * Real.exp (s * H)) * Real.exp (s * ∑ j ∈ univ.erase i, E j) := by
  have hsum : E i + ∑ j ∈ univ.erase i, E j = ∑ j, E j :=
    Finset.add_sum_erase univ E (mem_univ i)
  have hexp : Real.exp (-s * (H + ∑ j, E j)) =
      Real.exp (-s * E i) * Real.exp (-(s * H + s * ∑ j ∈ univ.erase i, E j)) := by
    rw [← Real.exp_add, ← hsum]
    congr 1
    ring
  rw [hexp, ← mul_assoc, exp_rescale]
  simp only [clippedClock, Real.exp_add, mul_assoc]

/-- Lemma 4: all dependence between minimum and sum is retained.
`hTransfer` is the sole product-measure/Fubini interface and is explicit in the statement. -/
theorem joint_clock_smallball {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    (P : EventProbability Ω) (marginal : ι → EventProbability ℝ)
    (E : ι → Ω → ℝ) (rate : ι → ℝ) (H s α : ℝ)
    (hExp : ∀ i, ExponentialMarginal (marginal i) id (rate i))
    (hs : 0 < s) (hα : 0 < α) (hα1 : α ≤ 1)
    (hRate : ∀ i, α * s < rate i)
    (hTransfer : IndependentScaleTransfer P marginal E rate s α)
    (x : ℝ) (hx : 0 < x) :
    P.prob (smallClockEvent E H s x) ≤ smallBallConstant rate H s α * x ^ α := by
  classical
  let A : ι → Set Ω := fun i => {ω | min (E i ω) 1 *
    Real.exp (-s * (H + ∑ j, E j ω)) ≤ x}
  have hset : smallClockEvent E H s x = {ω | ∃ i ∈ univ, ω ∈ A i} := by
    ext ω
    simp [smallClockEvent, A]
  have hpow : (x * Real.exp (s * H)) ^ α =
      x ^ α * Real.exp (α * s * H) := by
    rw [Real.mul_rpow hx.le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    congr 1
    ring
  have hEach : ∀ i, P.prob (A i) ≤
      (rate i * Real.exp s + 1) * (x * Real.exp (s * H)) ^ α *
      otherMoment rate (α * s) i := by
    intro i
    have hc : 0 ≤ rate i * Real.exp s + 1 := by
      have hr := (hExp i).rate_pos
      positivity
    have ht := hTransfer i (rate i * Real.exp s + 1) hc
      (fun y hy => exponential_clipped_smallball (marginal i) id (rate i) s α
        (hExp i) hs hα hα1 (hRate i).le y hy)
      (x * Real.exp (s * H)) (mul_pos hx (Real.exp_pos _))
    have hAi : A i = {ω | clippedClock s (E i ω) ≤
        (x * Real.exp (s * H)) * Real.exp (s * remainingClockSum E i ω)} := by
      ext ω
      exact clock_event_rescale (fun j => E j ω) i H s x
    rw [hAi]
    exact ht
  calc
    P.prob (smallClockEvent E H s x)
        ≤ ∑ i, P.prob (A i) := by rw [hset]; exact finite_union_bound P univ A
    _ ≤ ∑ i, (rate i * Real.exp s + 1) * (x * Real.exp (s * H)) ^ α *
          otherMoment rate (α * s) i := Finset.sum_le_sum fun i _ => hEach i
    _ = smallBallConstant rate H s α * x ^ α := by
      rw [hpow]
      unfold smallBallConstant
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

end EstimatedGenes
