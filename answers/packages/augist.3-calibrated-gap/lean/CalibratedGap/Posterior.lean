module

public import CalibratedGap.Reporting
public import CalibratedGap.Grid

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset

namespace CalibratedGap

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-- `thm:posterior` Averaging conditional draws through successive finite channels agrees with composing the channels first. -/
theorem kernelMixture {H : Type} (q : G → ℝ) (A : G → Ω → ℝ) (P : Ω → H → ℝ) :
    marginal (marginal q A) P = marginal q (fun g => marginal (A g) P) := by
  funext h
  simp only [marginal,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

/-- `thm:posterior` A posterior draw preserves its reference prior under the data-generating kernel. -/
theorem kernelStationary (q : G → ℝ) (A : G → Ω → ℝ) (P : Ω → G → ℝ)
    (hA : ∀ g, Law (A g))
    (h : ∀ w g, marginal q A w * P w g = q g * A g w) :
    marginal q (fun g => marginal (A g) P) = q := by
  rw [← kernelMixture]
  funext g
  change (∑ w, marginal q A w * P w g) = _
  simp only [h, ← mul_sum, (hA g).2,mul_one]

/-- `cor:prior` Known prior discrepancy bounds the null positive-part expectation even with an unknown shared likelihood. -/
theorem priorShift (p q Y : G → ℝ) (A : G → Ω → ℝ) (P : Ω → G → ℝ)
    (hA : ∀ g, Law (A g)) (hP : ∀ w, Law (P w))
    (h : ∀ w g, marginal q A w * P w g = q g * A g w)
    (c κ H : ℝ) (hH : ∀ g, max (Y g - c) 0 ≤ H) :
    stopLoss (marginal (marginal p A) P) Y c ≤ κ * stopLoss q Y c +
      discrepancy p q κ * H := by
  rw [kernelMixture]
  have hh := robustReport p q (fun g => marginal (A g) P) Y
    (fun g => lawMarginal _ _ (hA g) hP) c κ H hH
  rw [kernelStationary q A P hA h] at hh
  exact hh

/-- `cor:prior` The positive discrepancy can be certified on a common grid with a sum of polynomial moduli. -/
theorem discrepancyGrid {d k : ℕ} (hk : 0 < k) (P : G → Coeff d)
    (x : Fin d → ℝ) (hx : Cube x) (q : G → ℝ) (κ M : ℝ)
    (hM : ∀ g : Fin d → Fin (k+1), discrepancy (fun i => eval (P i) (gridPoint g)) q κ ≤ M) :
    discrepancy (fun i => eval (P i) x) q κ ≤ M + (∑ i, modulus (P i))/(2*(k:ℝ)) := by
  choose g hg using fun j => nearest hk (x := x j) (hx j)
  apply le_trans _ (add_le_add (hM g) le_rfl)
  unfold discrepancy
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he := polyDiff (P i) hx (gridInside hk g) (δ := 1/(2*(k:ℝ))) hg
  rw [← mul_div_assoc,mul_one] at he
  apply max_le
  · linarith [(abs_le.mp he).2, le_max_left (eval (P i) (gridPoint g) - κ * q i) 0]
  · exact add_nonneg (le_max_right ..) ((abs_nonneg _).trans he)

end CalibratedGap
