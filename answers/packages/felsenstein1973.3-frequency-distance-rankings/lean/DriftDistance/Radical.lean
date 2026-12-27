module
public import DriftDistance.Defs
@[expose] public noncomputable section
namespace DriftDistance
open Real

theorem sign_test (A B z : ℤ) (hA : 0≤A) (hB : 0≤B) (hz : 0≤z) :
    (0 ≤ signCore A B z ↔ (z:ℝ) ≤ sqrt A-sqrt B) ∧
    (signCore A B z≤0 ↔ sqrt A-sqrt B≤(z:ℝ)) := by
  have a : (0:ℝ) ≤ A := by exact_mod_cast hA
  have b : (0:ℝ) ≤ B := by exact_mod_cast hB
  have t : (0:ℝ) ≤ z := by exact_mod_cast hz
  have l : ((z:ℝ) ≤ sqrt A-sqrt B) ↔
      2*(z:ℝ)*sqrt B ≤ A-B-(z:ℝ)^2 := by
    rw [le_sub_iff_add_le,←sq_le_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt a]
    constructor <;> intro h <;> nlinarith [sq_sqrt b]
  have r : (sqrt A-sqrt B≤(z:ℝ)) ↔
      (A:ℝ)-B-(z:ℝ)^2 ≤ 2*(z:ℝ)*sqrt B := by
    rw [sub_le_iff_le_add,←sq_le_sq₀ (sqrt_nonneg _) (by positivity),sq_sqrt a]
    constructor <;> intro h <;> nlinarith [sq_sqrt b]
  rw [l,r,signCore]
  dsimp only
  split
  · rename_i h
    have d : (A:ℝ)-B-(z:ℝ)^2 < 0 := by exact_mod_cast h
    have p : 0 ≤ 2*(z:ℝ)*sqrt B := by positivity
    exact ⟨iff_of_false (by decide) (not_le.mpr (d.trans_le p)),
      iff_of_true (by decide) (d.le.trans p)⟩
  rename_i h
  have d : 0 ≤ (A:ℝ)-B-(z:ℝ)^2 := by exact_mod_cast le_of_not_gt h
  have p : 0 ≤ 2*(z:ℝ)*sqrt B := by positivity
  have eq : (2*(z:ℝ)*sqrt B)^2 = 4*(z:ℝ)^2*B := by rw [mul_pow,sq_sqrt b];ring
  rw [Int.sign_nonneg_iff,Int.sign_nonpos_iff,sub_nonneg,sub_nonpos,
    ←sq_le_sq₀ p d,←sq_le_sq₀ d p,eq]
  constructor <;> norm_cast

theorem radical_order (A B z : ℤ) (hA : 0≤A) (hB : 0≤B) :
    0≤radSign A B z ↔ (z:ℝ)≤Real.sqrt A-Real.sqrt B := by
  unfold radSign
  split
  · rename_i h
    rw [neg_nonneg,(sign_test B A (-z) hB hA (by omega)).2,Int.cast_neg]
    constructor <;> intro <;> linarith
  exact (sign_test A B z hA hB (by omega)).1
end DriftDistance
