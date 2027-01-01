module

public import ContinuousLikelihood.Defs

@[expose] public noncomputable section

open scoped BigOperators
open Finset

namespace ContinuousLikelihood

/-- Normalizing upward-rounded entries preserves a stochastic row and provides a common envelope.  Paper `lem:grid`. -/
theorem rounded_row_dominates (r m : ℕ) (hm : 0 < m) (p : Law (Fin r))
    (hp : ProbabilityLaw p) :
    ProbabilityLaw (roundRow m p) ∧
      ∀ i, p i ≤ (1 + (r : ℝ) / m) * roundRow m p i := by
  let u := fun i : Fin r => ((⌈(m : ℝ) * p i⌉ : ℤ) : ℝ)
  let total := ∑ i, u i
  have mp : 0 < (m : ℝ) := by exact_mod_cast hm
  have lower (i : Fin r) : (m : ℝ) * p i ≤ u i := Int.le_ceil _
  have upper (i : Fin r) : u i ≤ (m : ℝ) * p i + 1 := (Int.ceil_lt_add_one _).le
  have un (i : Fin r) : 0 ≤ u i := (mul_nonneg mp.le (hp.1 i)).trans (lower i)
  have tlo : (m : ℝ) ≤ total := by
    have h := sum_le_sum (s := (univ : Finset (Fin r))) fun i _ => lower i
    simpa [← mul_sum, hp.2] using h
  have thi : total ≤ (m : ℝ) + r := by
    have h := sum_le_sum (s := (univ : Finset (Fin r))) fun i _ => upper i
    simpa [sum_add_distrib, ← mul_sum, hp.2] using h
  have tp : 0 < total := mp.trans_le tlo
  have row (i : Fin r) : roundRow m p i = u i / total := rfl
  refine ⟨⟨fun i => by rw [row]; exact div_nonneg (un i) tp.le, ?_⟩, ?_⟩
  · simp_rw [row]
    rw [← sum_div, div_self tp.ne']
  · intro i
    rw [row]
    calc
      p i ≤ u i / m := (le_div_iff₀ mp).mpr (by simpa [mul_comm] using lower i)
      _ ≤ (1 + (r : ℝ) / m) * (u i / total) := by
        have ratio : (1 : ℝ) / m ≤ (1 + (r : ℝ) / m) / total := by
          apply (le_div_iff₀ tp).mpr
          rw [one_div_mul_eq_div]
          simpa [add_div, div_self mp.ne'] using div_le_div_of_nonneg_right thi mp.le
        have le := mul_le_mul_of_nonneg_left ratio (un i)
        convert le using 1 <;> ring

/-- A factorwise envelope remains valid after summing over hidden assignments.  Paper `lem:grid`. -/
theorem likelihood_factors_dominate {H : Type*} [Fintype H] {k : ℕ}
    (f g : H → Fin k → ℝ) (c : ℝ) (positive : ∀ h i, 0 ≤ f h i)
    (dom : ∀ h i, f h i ≤ c * g h i) :
    (∑ h, ∏ i, f h i) ≤ c ^ k * ∑ h, ∏ i, g h i := by
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  have constant : (∏ _ : Fin k, c) = c ^ k := by simp
  rw [← constant, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => positive h i) (fun i _ => dom h i)

private theorem affinity_as_inner {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) : affinity p q = ∑ x, Real.sqrt (p x) * Real.sqrt (q x) := by
  unfold affinity
  exact sum_congr rfl fun x _ => Real.sqrt_mul (hp.1 x) _

/-- Total variation controls the finite Bhattacharyya affinity.  Paper `prop:tail`. -/
theorem affinity_deficit {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ 1 + (-tv p q ^ 2 / 2) := by
  let a := fun x => Real.sqrt (p x)
  let b := fun x => Real.sqrt (q x)
  let s := affinity p q
  have inner : (∑ x, a x * b x) = s := (affinity_as_inner p q hp).symm
  have a2 : ∑ x, a x ^ 2 = 1 := by simpa [a, Real.sq_sqrt, hp.1] using hp.2
  have b2 : ∑ x, b x ^ 2 = 1 := by simpa [b, Real.sq_sqrt, hq.1] using hq.2
  have diff : ∑ x, (a x - b x) ^ 2 = 2 - 2 * s := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [a2,b2,inner]
    ring
  have plus : ∑ x, (a x + b x) ^ 2 = 2 + 2 * s := by
    simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [a2,b2,inner]
    ring
  have tv2 : (2 * tv p q) ^ 2 ≤ (2 - 2 * s) * (2 + 2 * s) := by
    have eq (x : Ω) : |p x - q x| = |a x - b x| * (a x + b x) := by
      have factor : p x - q x = (a x - b x) * (a x + b x) := by
        rw [mul_comm, ← sq_sub_sq]
        simp [a,b, Real.sq_sqrt, hp.1,hq.1]
      rw [factor, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h := sum_mul_sq_le_sq_mul_sq univ (fun x => |a x - b x|) (fun x => a x + b x)
    simp only [sq_abs, ← eq, diff, plus] at h
    convert h using 2
    unfold tv
    ring
  calc
    affinity p q = s := rfl
    _ ≤ 1 + (-tv p q ^ 2 / 2) := by nlinarith [sq_nonneg (1 - s)]

/-- The exponential affinity bound for independent repetitions.  Paper `prop:tail`. -/
theorem affinity_upper_bound {Ω : Type*} [Fintype Ω] (p q : Law Ω)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) :
    affinity p q ≤ Real.exp (-tv p q ^ 2 / 2) := by
  calc
    _ ≤ 1 + (-tv p q ^ 2 / 2) := affinity_deficit p q hp hq
    _ ≤ Real.exp (-tv p q ^ 2 / 2) := by simpa only [add_comm] using Real.add_one_le_exp (-tv p q ^ 2 / 2)

end ContinuousLikelihood
