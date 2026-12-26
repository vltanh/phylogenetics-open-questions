import CompleteHistory.Main

/-!
# Nonuniform root priors: a five-state weighted reduction

This is a source-level Lean draft, deliberately NOT compiled. The complete
posterior-to-constrained-cost bridge and the limit transfer of the addendum
remain explicit formalization tasks; no kernel-level completeness is claimed.
The exact dynamical definitions below are independent of numerical fitting.
-/

namespace CompleteHistory

noncomputable section

structure PriorHist where
  negTwo : ℝ
  negOne : ℝ
  zero : ℝ
  posOne : ℝ
  posTwo : ℝ

def PriorHist.negative (H : PriorHist) : ℝ := H.negTwo + H.negOne
def PriorHist.positive (H : PriorHist) : ℝ := H.posOne + H.posTwo

/-- Associative-looking five-state *tree merge*; only the signs of each
child's root-cost gap are needed after attaching its parent edge. -/
def priorCombine (t : ℝ) (L R : PriorHist) : PriorHist where
  negTwo := L.negative * R.negative
  negOne := L.negative * R.zero + L.zero * R.negative
  zero := L.zero * R.zero +
    t * (L.positive * R.negative + L.negative * R.positive)
  posOne := L.positive * R.zero + L.zero * R.positive
  posTwo := L.positive * R.positive

/-- Leaf entries are sign sentinels, not constrained assignments to an
incompatible observed leaf state. All root differences at forks lie in [-2,2]. -/
def priorHist (t : ℝ) : Tree → PriorHist
  | .leaf => ⟨0, 1, 0, 1, 0⟩
  | .fork l r => priorCombine t (priorHist t l) (priorHist t r)

/-- q^(number of edges) times the weighted one-history MAP mass. -/
def priorHistogramAccuracy (p alpha : ℝ) (T : Tree) : ℝ :=
  if T = .leaf then 1 else
    let t := p / (1 - p)
    let H := priorHist t T
    (1 - p) ^ edgeCount T *
      (H.negTwo * max (alpha * t ^ 2) (1 - alpha) +
       H.negOne * max (alpha * t) (1 - alpha) +
       H.zero * max alpha (1 - alpha) +
       H.posOne * max alpha ((1 - alpha) * t) +
       H.posTwo * max alpha ((1 - alpha) * t ^ 2))

/-- Positive and negative difference histograms match under leaf-complement. -/
theorem priorCombine_sym (t : ℝ) (L R : PriorHist)
    (hL : L.negTwo = L.posTwo ∧ L.negOne = L.posOne)
    (hR : R.negTwo = R.posTwo ∧ R.negOne = R.posOne) :
    (priorCombine t L R).negTwo = (priorCombine t L R).posTwo ∧
    (priorCombine t L R).negOne = (priorCombine t L R).posOne := by
  rcases hL with ⟨hL2, hL1⟩
  rcases hR with ⟨hR2, hR1⟩
  unfold priorCombine PriorHist.negative PriorHist.positive
  constructor <;> dsimp <;> rw [hL2, hL1, hR2, hR1] <;> ring

theorem priorHist_sym (t : ℝ) (T : Tree) :
    (priorHist t T).negTwo = (priorHist t T).posTwo ∧
    (priorHist t T).negOne = (priorHist t T).posOne := by
  induction T with
  | leaf => simp [priorHist]
  | fork l r hl hr =>
      exact priorCombine_sym t _ _ hl hr

/-- Componentwise nonnegativity, including the sign-sentinel leaf. -/
theorem priorHist_nonnegative (t : ℝ) (ht : 0 ≤ t) (T : Tree) :
    0 ≤ (priorHist t T).negTwo ∧
    0 ≤ (priorHist t T).negOne ∧
    0 ≤ (priorHist t T).zero ∧
    0 ≤ (priorHist t T).posOne ∧
    0 ≤ (priorHist t T).posTwo := by
  induction T with
  | leaf => simp [priorHist]
  | fork l r hl hr =>
      rcases hl with ⟨hln2, hln1, hl0, hlp1, hlp2⟩
      rcases hr with ⟨hrn2, hrn1, hr0, hrp1, hrp2⟩
      have hln : 0 ≤ (priorHist t l).negative := add_nonneg hln2 hln1
      have hlp : 0 ≤ (priorHist t l).positive := add_nonneg hlp1 hlp2
      have hrn : 0 ≤ (priorHist t r).negative := add_nonneg hrn2 hrn1
      have hrp : 0 ≤ (priorHist t r).positive := add_nonneg hrp1 hrp2
      simp only [priorHist, priorCombine]
      exact ⟨mul_nonneg hln hrn,
        add_nonneg (mul_nonneg hln hr0) (mul_nonneg hl0 hrn),
        add_nonneg (mul_nonneg hl0 hr0)
          (mul_nonneg ht (add_nonneg (mul_nonneg hlp hrn) (mul_nonneg hln hrp))),
        add_nonneg (mul_nonneg hlp hr0) (mul_nonneg hl0 hrp),
        mul_nonneg hlp hrp⟩

/-- The tie histogram is bounded by twice t times the positive-gap histogram.
This is an inductive algebraic invariant of the five-state merge. -/
theorem priorHist_tie_bound (t : ℝ) (ht : 0 ≤ t) (T : Tree) :
    (priorHist t T).zero ≤ 2 * t * (priorHist t T).positive := by
  induction T with
  | leaf => simp [priorHist, PriorHist.positive, ht]
  | fork l r hl hr =>
      have hL := priorHist_nonnegative t ht l
      have hR := priorHist_nonnegative t ht r
      have hL0 := hL.2.2.1
      have hR0 := hR.2.2.1
      have hLp : 0 ≤ (priorHist t l).positive := add_nonneg hL.2.2.2.1 hL.2.2.2.2
      have hRp : 0 ≤ (priorHist t r).positive := add_nonneg hR.2.2.2.1 hR.2.2.2.2
      have hsymL := priorHist_sym t l
      have hsymR := priorHist_sym t r
      have hnL : (priorHist t l).negative = (priorHist t l).positive := by
        simp [PriorHist.negative, PriorHist.positive, hsymL.1, hsymL.2]
      have hnR : (priorHist t r).negative = (priorHist t r).positive := by
        simp [PriorHist.negative, PriorHist.positive, hsymR.1, hsymR.2]
      have hmul : (priorHist t l).zero * (priorHist t r).zero ≤
          (priorHist t l).zero * (2 * t * (priorHist t r).positive) :=
        mul_le_mul_of_nonneg_left hr hL0
      change (priorCombine t (priorHist t l) (priorHist t r)).zero ≤
        2 * t * (priorCombine t (priorHist t l) (priorHist t r)).positive
      simp only [priorCombine, PriorHist.positive, PriorHist.negative] at *
      nlinarith [mul_nonneg ht hLp, mul_nonneg ht hRp]

end
end CompleteHistory
