module

public import AugistLikelihood.Integral
public import AugistLikelihood.CountDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace AugistLikelihood

lemma pairs_succ (i : ℕ) : pairs (i+1) = pairs i + i := by
  simp [pairs, Nat.choose_succ_succ, add_comm]

lemma pairs_mono : Monotone pairs :=
  monotone_nat_of_le_succ fun i => by rw [pairs_succ]; omega

private lemma prolong_bounds {r : ℕ} (a : ℕ) (ts : Terms) (ha : a ≤ r)
    (h : ∀ d c, (d,c) ∈ ts → a ≤ d ∧ d ≤ r) :
    ∀ d c, (d,c) ∈ prolong r ts → a ≤ d ∧ d ≤ r := by
  induction ts with
  | nil => simp [prolong]
  | cons p ts ih =>
    obtain ⟨e, k⟩ := p
    intro d c hm
    simp only [prolong, List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hm
    · exact h d k (by simp)
    · exact ⟨ha, le_rfl⟩
    · exact ih (fun u v h' => h u v (List.mem_cons_of_mem _ h')) d c hm

/-- `lem:bounds` Bounds on every exponent of a count polynomial. -/
theorem termBounds (i j d : ℕ) (c : ℚ) (hm : (d,c) ∈ countTerms i j) :
    pairs j ≤ d ∧ d ≤ pairs i := by
  induction i generalizing d c with
  | zero =>
    by_cases h : j = 0
    · subst j
      simp [countTerms] at hm
      simp [hm.1, pairs]
    · simp [countTerms, h] at hm
  | succ i ih =>
    rw [countTerms] at hm
    split at hm
    · subst j
      simp at hm
      simp [hm.1]
    split at hm
    next h =>
      exact prolong_bounds _ _ (pairs_mono (Nat.le_succ_of_le h.2))
        (fun e k h' => ⟨(ih e k h').1, (ih e k h').2.trans (pairs_mono (Nat.le_succ _))⟩)
        d c hm
    · simp at hm

lemma eval_continuous (ts : Terms) : Continuous (fun x => evalTerms x ts) := by
  induction ts with
  | nil => simp [evalTerms, continuous_const]
  | cons p ts ih =>
    obtain ⟨d,c⟩ := p
    exact (continuous_const.mul (continuous_id.pow d)).add ih

private lemma exponential_power (t : ℝ) (d : ℕ) :
    (Real.exp (-t)) ^ d = Real.exp (-(d:ℝ) * t) := by
  rw [← Real.exp_natCast_mul, mul_neg, neg_mul]

lemma interval_density (r t : ℝ) (ts : Terms) :
    IntervalIntegrable
      (fun u => r * Real.exp (-r*u) * evalTerms (Real.exp (-(t-u))) ts)
      MeasureTheory.volume 0 t := by
  exact ((show Continuous (fun u => r * Real.exp (-r*u)) by fun_prop).mul
    ((eval_continuous ts).comp (show Continuous (fun u => Real.exp (-(t-u))) by fun_prop))).intervalIntegrable _ _

private lemma prolong_eq (r : ℕ) (ts : Terms) (t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ d c, (d,c) ∈ ts → d < r) :
    evalTerms (Real.exp (-t)) (prolong r ts) =
    ∫ u in 0..t, r * Real.exp (-(r:ℝ)*u) * evalTerms (Real.exp (-(t-u))) ts := by
  induction ts with
  | nil => simp [prolong, evalTerms]
  | cons p ts ih =>
    obtain ⟨d,c⟩ := p
    have hd : (d:ℝ) < r := by exact_mod_cast hr d c (by simp)
    have h := deathTransitionIntegral {d} (fun _ => c) t r ht (by simpa using hd)
    simp only [sum_singleton] at h
    simp only [prolong, evalTerms, exponential_power, mul_add]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (interval_density r t ts), h, ih (fun e k hm => hr e k (List.mem_cons_of_mem _ hm))]
    push_cast
    ring

/-- `thm:recursion` The polynomial realizes the first-event recurrence at every positive count. -/
theorem countRecursion (i j : ℕ) (t : ℝ) (ht : 0 ≤ t) (hj : j ≤ i) :
    countMass (Real.exp (-t)) (i+1) j =
    ∫ u in 0..t, (pairs (i+1):ℝ) * Real.exp (-(pairs (i+1):ℝ)*u) *
      countMass (Real.exp (-(t-u))) i j := by
  by_cases hz : j = 0
  · subst j
    cases i with
    | zero => simp [countMass, countTerms, evalTerms, pairs]
    | succ i => simp [countMass, countTerms, evalTerms]
  rw [countMass, countTerms, ite_eq_right (by omega), ite_eq_left ⟨Nat.pos_of_ne_zero hz,hj⟩]
  apply prolong_eq _ _ _ ht
  intro d c hm
  have := (termBounds i j d c hm).2
  rw [pairs_succ]
  omega

/-- `lem:diagonal` The no-event term, including an empty population. -/
theorem countDiagonal (i : ℕ) (x : ℝ) :
    countMass x i i = x ^ pairs i := by
  cases i with
  | zero => simp [countMass, countTerms, evalTerms, pairs]
  | succ i => simp [countMass, countTerms, evalTerms]

lemma rational_eval (ts : Terms) (x : ℚ) : RationalValue (evalTerms x ts) := by
  induction ts with
  | nil => exact ⟨0, by simp [evalTerms]⟩
  | cons p ts ih =>
    obtain ⟨d,c⟩ := p
    obtain ⟨z,hz⟩ := ih
    exact ⟨c*x^d + z, by simp [evalTerms, hz]⟩

/-- `thm:rational` Rational retentions give rational count masses. -/
theorem countRational (i j : ℕ) (x : ℚ) :
    RationalValue (countMass x i j) := by
  exact rational_eval _ _

end AugistLikelihood
