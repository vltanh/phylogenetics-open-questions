module
public import SnpOracleNoise.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace SnpOracleNoise
open Finset Filter
open scoped Classical

theorem overlap {Ω : Type} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r) :
    ∑ i, min (p i) (r i) = 1 - tv p r := by
  have term (i : Ω) : |p i - r i| = p i + r i - 2 * min (p i) (r i) := by
    rcases le_total (p i) (r i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [tv,term]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,hp.2,hr.2]
  ring

theorem normalized {Ω : Type} [Fintype Ω] (ℓ : ℕ) (p : Ω → ℝ)
    (hp : isLaw p) : isLaw (productLaw ℓ p) := by
  refine ⟨fun x => by unfold productLaw iidMass; exact prod_nonneg fun i _ => hp.1 (x i), ?_⟩
  unfold productLaw iidMass
  rw [← Fintype.prod_sum (κ := fun _ : Fin ℓ => Ω) (fun _ => p)]
  simp [hp.2]

theorem productsTV {Ω : Type} [Fintype Ω] (p r : Ω → ℝ) (hp : isLaw p) (hr : isLaw r)
    (ℓ : ℕ) : tv (productLaw ℓ p) (productLaw ℓ r) ≤
      1 - (1 - tv p r)^ℓ := by
  have h : (1 - tv p r)^ℓ ≤ 1 - tv (productLaw ℓ p) (productLaw ℓ r) := by
    rw [← overlap _ _ (normalized _ _ hp) (normalized _ _ hr),← overlap _ _ hp hr]
    let s (i : Ω) := min (p i) (r i)
    have n (i : Ω) : 0 ≤ s i := le_min (hp.1 i) (hr.1 i)
    calc
      _ = ∑ x : Fin ℓ → Ω, ∏ j, s (x j) := by
        rw [← Fintype.prod_sum (κ := fun _ : Fin ℓ => Ω) (fun _ => s)]
        simp [s]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        exact le_min (prod_le_prod₀ (fun j _ => n (x j)) (fun _ _ => min_le_left _ _))
          (prod_le_prod₀ (fun j _ => n (x j)) (fun _ _ => min_le_right _ _))
  linarith

theorem testing_overlap {k : ℕ} {p q : Observation → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (test : (Fin k → Observation) → Bool → ℝ) (htest : randomizedTest test) :
    (1 - tv p q)^k / 2 ≤ max (testError false p test) (testError true q test) := by
  let P := productLaw k p
  let Q := productLaw k q
  have hP : isLaw P := normalized k p ⟨hp,hp₁⟩
  have hQ : isLaw Q := normalized k q ⟨hq,hq₁⟩
  have bd : (1 - tv p q)^k ≤ ∑ i, min (P i) (Q i) := by
    rw [overlap P Q hP hQ]
    linarith only [productsTV p q ⟨hp,hp₁⟩ ⟨hq,hq₁⟩ k]
  have total : (1 - tv p q)^k ≤ testError false p test + testError true q test := by
    unfold testError
    conv_rhs =>
      lhs
      rw [← hP.2]
    conv_rhs =>
      rhs
      rw [← hQ.2]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine bd.trans (sum_le_sum fun i _ => ?_)
    obtain ⟨a,b,h⟩ := htest i
    change min (P i) (Q i) ≤ P i - P i * test i false + (Q i - Q i * test i true)
    have e : min (P i) (Q i) =
        min (P i) (Q i) * test i true + min (P i) (Q i) * test i false := by
      rw [← mul_add, add_comm, h, mul_one]
    linarith only [e, mul_le_mul_of_nonneg_right (min_le_left (P i) (Q i)) b,
      mul_le_mul_of_nonneg_right (min_le_right (P i) (Q i)) a,
      congrArg (fun x => P i * x) h, congrArg (fun x => Q i * x) h]
  linarith only [total, le_max_left (testError false p test) (testError true q test),
    le_max_right (testError false p test) (testError true q test)]

theorem testing_bound {k : ℕ} {p q : Observation → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (test : (Fin k → Observation) → Bool → ℝ) (htest : randomizedTest test) :
    max 0 (1 - k*tv p q) / 2 ≤ max (testError false p test) (testError true q test) := by
  apply le_trans _ (testing_overlap hp hq hp₁ hq₁ test htest)
  have nn : 0 ≤ 1 - tv p q := by
    rw [← overlap _ _ ⟨hp,hp₁⟩ ⟨hq,hq₁⟩]
    exact sum_nonneg fun i _ => le_min (hp i) (hq i)
  gcongr
  refine max_le (pow_nonneg nn k) ?_
  have z := one_add_mul_le_pow (show -2 ≤ -tv p q by linarith only [nn]) k
  rw [sub_eq_add_neg]
  convert z using 1
  ring

end SnpOracleNoise
