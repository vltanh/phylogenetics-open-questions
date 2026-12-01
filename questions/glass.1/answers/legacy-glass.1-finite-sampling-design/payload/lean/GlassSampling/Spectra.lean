import GlassSampling.Model

namespace GlassSampling
open Polynomial MeasureTheory

@[simp] theorem area_zero : area 0 = 0 := by simp [area]

@[simp] theorem area_add (p q : Poly) : area (p + q) = area p + area q := by
  exact Polynomial.sum_add_index p q _ (by intro n; simp)
    (by intro n a b; exact add_div a b n)

@[simp] theorem area_monomial (n : ℕ) (a : ℝ) : area (monomial n a) = a / n := by
  exact Polynomial.sum_monomial_index a _ (by simp)

@[simp] theorem area_C_power (a : ℝ) (n : ℕ) : area (C a * X ^ n) = a / n := by
  rw [C_mul_X_pow_eq_monomial, area_monomial]

theorem area_euler (p : Poly) : area (euler p) = p.eval 1 - p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]; ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    cases n with
    | zero => simp [euler]
    | succ n =>
      rw [euler_C_mul, euler_power, ← mul_assoc, ← map_mul, area_C_power]
      simp
      exact mul_div_cancel_right₀ a (by positivity : (n : ℝ) + 1 ≠ 0)

theorem trace_expansion (p : Poly) (t : ℝ) :
    trace p t = ∑ n ∈ p.support, p.coeff n * Real.exp (-(n : ℝ) * t) := by
  simp only [trace, eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← Real.exp_natCast_mul]
  ring_nf

/-- This integral theorem permits signed coefficients; no positivity assumption is hidden. -/
theorem area_integral (p : Poly) (h0 : p.coeff 0 = 0) :
    (∫ t : ℝ in Set.Ioi 0, trace p t) = area p := by
  have hpos : ∀ n ∈ p.support, 0 < n := by
    intro n hn
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    exact (Polynomial.mem_support_iff.mp hn) h0
  have hint : ∀ n ∈ p.support,
      Integrable (fun t : ℝ => p.coeff n * Real.exp (-(n : ℝ) * t))
        (volume.restrict (Set.Ioi 0)) := by
    intro n hn
    have hnreal : (0 : ℝ) < n := by exact_mod_cast hpos n hn
    exact (integrableOn_exp_mul_Ioi (by linarith : -(n : ℝ) < 0) 0).const_mul _
  simp_rw [trace_expansion]
  rw [integral_finsetSum p.support hint]
  simp only [area, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro n hn
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hpos n hn
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(n : ℝ) < 0)]
  simp [div_eq_mul_inv]

theorem trace_derivative (p : Poly) (t : ℝ) :
    HasDerivAt (trace p) (-trace (euler p) t) t := by
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id' t).neg
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa only [mul_neg, mul_one] using hneg.exp
  have h := (p.hasDerivAt (Real.exp (-t))).comp t hexp
  convert h using 1
  · rfl
  · simp only [trace, euler, eval_mul, eval_X]
    ring

theorem join_conserves (p q : Marked) (hp : Conserves p) (hq : Conserves q) :
    Conserves (join p q) := by
  simp only [Conserves, join] at *
  rw [euler_mul, hp, hq]
  ring

theorem combine_conserves (ps : List Marked) (h : ∀ p ∈ ps, Conserves p) :
    Conserves (combine ps) := by
  induction ps with
  | nil => simp [combine, unit, Conserves, euler]
  | cons p ps ih =>
    exact join_conserves p (combine ps) (h p (by simp))
      (ih (by intro q hq; exact h q (by simp [hq])))

theorem join_vanishes_left (p q : Marked) (hp : Vanishes p) : Vanishes (join p q) := by
  rcases hp with ⟨hs, hg, hb⟩
  simp [Vanishes, join, hs, hg, hb]

theorem combine_vanishes (ps : List Marked) (hne : ps ≠ [])
    (h : ∀ p ∈ ps, Vanishes p) : Vanishes (combine ps) := by
  cases ps with
  | nil => contradiction
  | cons p ps => exact join_vanishes_left p (combine ps) (h p (by simp))

theorem combine_survival (ps : List Marked) :
    (combine ps).survival = (ps.map Marked.survival).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [combine, join, ih]

theorem join_associative (p q r : Marked) : join (join p q) r = join p (join q r) := by
  cases p; cases q; cases r
  simp only [join, Marked.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Exact mass accounting: pre-root successes plus both root causes sum to one. -/
theorem success_error (p : Marked) (hc : Conserves p) (hv : Vanishes p) :
    totalSuccess p + totalError p = 1 := by
  have h := area_euler p.survival
  rw [hc, area_add, hv.1] at h
  simp only [totalSuccess, totalError]
  linarith

/-- Any finite nonempty independent-locus spectrum list is evaluated by one coefficient sum. -/
theorem multilocus_formula (ps : List Marked) (hne : ps ≠ [])
    (hc : ∀ p ∈ ps, Conserves p) (hv : ∀ p ∈ ps, Vanishes p) :
    (∫ t : ℝ in Set.Ioi 0, trace (combine ps).bad t) = totalError (combine ps) ∧
    totalSuccess (combine ps) + totalError (combine ps) = 1 ∧
    (combine ps).survival = (ps.map Marked.survival).prod := by
  have hc' := combine_conserves ps hc
  have hv' := combine_vanishes ps hne hv
  exact ⟨area_integral _ hv'.2.2, success_error _ hc' hv', combine_survival ps⟩

theorem bounded_mul {p q : Poly} {a b : ℕ} (hp : Bounded p a) (hq : Bounded q b) :
    Bounded (p * q) (a + b) := by
  intro n hn
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have he : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : a < ij.1
  · simp [hp _ hi]
  · have hj : b < ij.2 := by omega
    simp [hq _ hj]

theorem join_degree (p q : Marked) (a b : ℕ)
    (hp : Bounded p.survival a ∧ Bounded p.good a ∧ Bounded p.bad a)
    (hq : Bounded q.survival b ∧ Bounded q.good b ∧ Bounded q.bad b) :
    Bounded (join p q).survival (a + b) ∧
    Bounded (join p q).good (a + b) ∧ Bounded (join p q).bad (a + b) := by
  exact ⟨bounded_mul hp.1 hq.1,
    bounded_add (bounded_mul hp.2.1 hq.1) (bounded_mul hp.1 hq.2.1),
    bounded_add (bounded_mul hp.2.2 hq.1) (bounded_mul hp.1 hq.2.2)⟩

end GlassSampling
