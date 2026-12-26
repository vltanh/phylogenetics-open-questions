module

public import GDLCollision.Coefficients
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open PowerSeries Finset
namespace GDLCollision
noncomputable section

def geometricPS (q : ℝ) : PowerSeries ℝ := mk fun n => q ^ n
def linearWeightedPS (w : ℝ) : PowerSeries ℝ := mk fun n => ((n : ℝ) + 1) * w ^ n

def kernelPS (q w : ℝ) : PowerSeries ℝ :=
  X * (2 * (linearWeightedPS w * geometricPS q) - linearWeightedPS w)

theorem geometricPS_relation (q : ℝ) :
    (1 - C q * X) * geometricPS q = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [geometricPS]
  | succ n => simp [geometricPS, coeff_succ_X_mul, pow_succ]; ring1

theorem linearWeightedPS_relation (w : ℝ) :
    (1 - C w * X) * linearWeightedPS w = geometricPS w := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, mul_assoc]
  cases n with
  | zero => simp [geometricPS, linearWeightedPS]
  | succ n =>
    simp [geometricPS, linearWeightedPS, coeff_succ_X_mul, pow_succ, Nat.cast_add]
    ring1

theorem linearWeightedPS_squared (w : ℝ) :
    (1 - C w * X) ^ 2 * linearWeightedPS w = 1 := by
  calc
    _ = (1 - C w * X) * ((1 - C w * X) * linearWeightedPS w) := by ring1
    _ = (1 - C w * X) * geometricPS w := by rw [linearWeightedPS_relation]
    _ = 1 := geometricPS_relation w

theorem kernelPS_coeff_zero (q w : ℝ) : coeff 0 (kernelPS q w) = 0 := by
  simp [kernelPS]

theorem kernelPS_coeff_succ (q w : ℝ) (m : ℕ) :
    coeff (m + 1) (kernelPS q w) = momentCoeff q w m := by
  rw [kernelPS, coeff_succ_X_mul]
  simp only [map_sub, coeff_ofNat_mul, coeff_mul, coeff_mk, linearWeightedPS, geometricPS]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- The exact rational generating function for the squared-family-size coefficients. -/
theorem kernelPS_rational (q w : ℝ) :
    (1 - C q * X) * (1 - C w * X) ^ 2 * kernelPS q w = X * (1 + C q * X) := by
  rw [kernelPS]
  calc
    _ = X * (2 * (((1 - C w * X) ^ 2 * linearWeightedPS w) *
          ((1 - C q * X) * geometricPS q)) -
        (1 - C q * X) * ((1 - C w * X) ^ 2 * linearWeightedPS w)) := by ring1
    _ = _ := by rw [linearWeightedPS_squared, geometricPS_relation]; ring1

/-- Multiplying by a nonzero denominator is injective; its constant coefficient is `A²`. -/
theorem rational_denominator_nonzero (q A D : ℝ) (hA : A ≠ 0) :
    (1 - C q * X) * (C A - C D * X) ^ 2 ≠ (0 : PowerSeries ℝ) := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp at h0
  exact hA h0

theorem scaled_kernelPS_rational (q A D K : ℝ) (hA : A ≠ 0) :
    (1 - C q * X) * (C A - C D * X) ^ 2 *
      (C (K / A ^ 2) * kernelPS q (D / A)) =
        C K * X * (1 + C q * X) := by
  have hD : C A - C D * X = C A * (1 - C (D / A) * X) := by
    simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul]
    field_simp
  rw [hD]
  calc
    _ = (C (A ^ 2) * C (K / A ^ 2)) *
      ((1 - C q * X) * (1 - C (D / A) * X) ^ 2 * kernelPS q (D / A)) := by
        simp only [map_pow]
        ring1
    _ = _ := by
      rw [kernelPS_rational, ← map_mul]
      have hK : A ^ 2 * (K / A ^ 2) = K := by field_simp
      rw [hK]
      ring1

/-- A rational coefficient certificate determines every coefficient uniquely. -/
theorem coefficients_of_rational_identity
    (f : PowerSeries ℝ) (q A D K : ℝ) (hA : A ≠ 0)
    (hf : (1 - C q * X) * (C A - C D * X) ^ 2 * f =
      C K * X * (1 + C q * X)) :
    coeff 0 f = 0 ∧ ∀ m : ℕ,
      coeff (m + 1) f = K / A ^ 2 * momentCoeff q (D / A) m := by
  have he : f = C (K / A ^ 2) * kernelPS q (D / A) := by
    apply mul_left_cancel₀ (rational_denominator_nonzero q A D hA)
    rw [hf, scaled_kernelPS_rational q A D K hA]
  rw [he]
  constructor
  · simp [kernelPS_coeff_zero]
  · intro m
    rw [coeff_C_mul, kernelPS_coeff_succ]

theorem linear_denominator_nonzero (A D : ℝ) (hA : A ≠ 0) :
    C A - C D * (X : PowerSeries ℝ) ≠ 0 := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp at h0
  exact hA h0

theorem coefficients_of_linear_identity
    (f : PowerSeries ℝ) (q A D : ℝ) (hA : A ≠ 0)
    (hf : (C A - C D * X) * f = 1 - C q * X) :
    coeff 0 f = 1 / A ∧ ∀ m : ℕ,
      coeff (m + 1) f = (D - A * q) / A ^ 2 * (D / A) ^ m := by
  have hD : C A - C D * X = C A * (1 - C (D / A) * X) := by
    simp only [mul_sub, mul_one, ← mul_assoc, ← map_mul]
    field_simp
  have he : f = C (1 / A) * ((1 - C q * X) * geometricPS (D / A)) := by
    apply mul_left_cancel₀ (linear_denominator_nonzero A D hA)
    rw [hf, hD]
    symm
    calc
      _ = C (A * (1 / A)) * (1 - C q * X) *
          ((1 - C (D / A) * X) * geometricPS (D / A)) := by
        simp only [map_mul]
        ring1
      _ = _ := by rw [geometricPS_relation]; field_simp; simp
  rw [he]
  constructor
  · simp [geometricPS]
  · intro m
    rw [coeff_C_mul, sub_mul, one_mul, mul_assoc]
    simp only [map_sub, coeff_C_mul, coeff_succ_X_mul, geometricPS, coeff_mk]
    simp only [pow_succ]
    field_simp
    <;> ring1

end
end GDLCollision
