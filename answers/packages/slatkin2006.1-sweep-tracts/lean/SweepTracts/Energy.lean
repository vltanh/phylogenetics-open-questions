module

public import SweepTracts.MosaicDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {S : Type*} [Fintype S]

/-- `prop:potential` Dirichlet form of the reversible generator. -/
theorem energy_formula (π : S → ℝ) (q : S → S → ℝ) (f g : S → ℝ)
    (hr : reversible π q) :
    2 * energy π q f g =
      ∑ x, ∑ y, π x * q x y * (f x - f y) * (g x - g y) := by
  let e (x y : S) := π x * f x * (q x y * (g x - g y))
  have hf : energy π q f g = ∑ x, ∑ y, e x y := by simp only [energy, lap, Finset.mul_sum, e]
  have hs : energy π q f g = ∑ x, ∑ y, e y x := by rw [hf, Finset.sum_comm]
  rw [two_mul]
  calc
    _ = (∑ x, ∑ y, e x y) + (∑ x, ∑ y, e y x) := congrArg₂ (· + ·) hf hs
    _ = _ := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      unfold e
      linear_combination f y * (g x - g y) * hr.2.2 x y

private theorem energy_symm (π : S → ℝ) (q : S → S → ℝ) (f g : S → ℝ)
    (hr : reversible π q) : energy π q f g = energy π q g f := by
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [energy_formula π q f g hr, energy_formula π q g f hr]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by ring)

private theorem energy_nonneg (π : S → ℝ) (q : S → S → ℝ) (f g : S → ℝ)
    (c : ℝ) (hr : reversible π q) :
    0 ≤ energy π q f f - 2 * c * energy π q g f + c^2 * energy π q g g := by
  have h0 : 0 ≤ 2 * energy π q (f - c • g) (f - c • g) := by
    rw [energy_formula _ _ _ _ hr]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [mul_assoc, ← sq]
    exact mul_nonneg (mul_nonneg (hr.1 i) (hr.2.1 i j)) (sq_nonneg _)
  have H : energy π q (f - c • g) (f - c • g) =
      energy π q f f - c * (energy π q f g + energy π q g f) + c^2 * energy π q g g := by
    have hL (i : S) : lap q (f - c • g) i = lap q f i - c * lap q g i := by
      simp only [lap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [energy, hL, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [H, energy_symm π q f g hr] at h0
  linarith

/-- `prop:potential` Mean reach bounded by the potential pairing. -/
theorem neutral_energy_bound (π : S → ℝ) (q : S → S → ℝ) (C : S → Bool)
    (u g : S → ℝ) (p : ℝ) (hr : reversible π q)
    (hu : killed q C 0 (fun x => if C x then 1 else 0) u)
    (hg : ∀ x, lap q g x = centered C p x) :
    (1-p)^2 * mean π u ≤ ∑ x, π x * centered C p x * g x := by
  have hu₁ : energy π q u u = mean π u := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := hu x
    cases h : C x <;> simp [h] at hx <;> simp [hx]
  have hu₂ : energy π q u g = (1-p) * mean π u := by
    simp only [energy, mean, Finset.mul_sum, hg, centered]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := hu x
    cases h : C x
    · simp [h] at hx
      simp [hx]
    · simp only [↓reduceIte]
      ring
  have hg₁ : energy π q g g = ∑ x, π x * centered C p x * g x := by
    simp only [energy, hg]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have h := energy_nonneg π q g u (1-p) hr
  rw [hu₁, hu₂, hg₁] at h
  linarith

end SweepTracts
