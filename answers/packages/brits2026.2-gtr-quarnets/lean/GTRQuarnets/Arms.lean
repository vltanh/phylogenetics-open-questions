module

public import GTRQuarnets.Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace GTRQuarnets

variable {d : ℕ}

/-- A positive factorization of pair moments has unique arms. -/
theorem recover_arm {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    Real.sqrt ((u * v) * (u * w) / (v * w)) = u := by
  have h : u * v * (u * w) / (v * w) = u ^ 2 := by field_simp
  rw [h, Real.sqrt_sq hu.le]

theorem arm_product {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Real.sqrt (x * y / z) * Real.sqrt (x * z / y) = x := by
  rw [← Real.sqrt_mul (by positivity)]
  have h : x * y / z * (x * z / y) = x ^ 2 := by field_simp
  rw [h, Real.sqrt_sq hx.le]

namespace Triangle

variable (p : Triangle d) (i : Mode d)

theorem f_pos : 0 < p.f i := by
  by_cases hi : i = 0
  · rw [hi, p.hf0]
    exact one_pos
  · exact (p.hf i hi).1

theorem m_pos : 0 < p.m i := add_pos (p.hA i) (mul_pos (p.hB i) (p.f_pos i))

theorem n_pos : 0 < p.n i := add_pos (mul_pos (p.hA i) (p.f_pos i)) (p.hB i)

theorem U_pos : 0 < p.U i :=
  Real.sqrt_pos.2 (div_pos (mul_pos (p.f_pos i) (p.m_pos i)) (p.n_pos i))

theorem V_pos : 0 < p.V i :=
  Real.sqrt_pos.2 (div_pos (mul_pos (p.f_pos i) (p.n_pos i)) (p.m_pos i))

theorem Z_pos : 0 < p.Z i :=
  Real.sqrt_pos.2 (div_pos (mul_pos (p.m_pos i) (p.n_pos i)) (p.f_pos i))

theorem UV : p.U i * p.V i = p.f i := arm_product (p.f_pos i) (p.m_pos i) (p.n_pos i)

theorem UZ : p.U i * p.Z i = p.m i := by
  simpa only [U, Z, m, n, parentLeft, hybridArm, mul_comm (p.f i)] using
    arm_product (p.m_pos i) (p.f_pos i) (p.n_pos i)

theorem VZ : p.V i * p.Z i = p.n i := by
  simpa only [V, Z, m, n, parentRight, hybridArm, mul_comm (p.f i), mul_comm (p.m i)] using
    arm_product (p.n_pos i) (p.f_pos i) (p.m_pos i)

theorem Z_sq : p.Z i ^ 2 = p.m i * p.n i / p.f i :=
  Real.sq_sqrt (div_pos (mul_pos (p.m_pos i) (p.n_pos i)) (p.f_pos i)).le

theorem m0 : p.m 0 = 1 := by simp [m, leftPair, p.hf0, p.weights]
theorem n0 : p.n 0 = 1 := by simp [n, rightPair, p.hf0, p.weights]

theorem U0 : p.U 0 = 1 := by
  change Real.sqrt (p.f 0 * p.m 0 / p.n 0) = _
  simp [p.hf0, p.m0, p.n0]

theorem V0 : p.V 0 = 1 := by
  change Real.sqrt (p.f 0 * p.n 0 / p.m 0) = _
  simp [p.hf0, p.m0, p.n0]

theorem Z0 : p.Z 0 = 1 := by
  change Real.sqrt (p.m 0 * p.n 0 / p.f 0) = _
  simp [p.hf0, p.m0, p.n0]

theorem U_lt (hi : i ≠ 0) : p.U i < p.ratio i := by
  apply (lt_div_iff₀ (p.Z_pos i)).2
  rw [p.UZ]
  exact add_lt_add_right (mul_lt_of_lt_one_right (p.hB i) (p.hf i hi).2) _

theorem V_lt (hi : i ≠ 0) : p.V i < p.ratio i := by
  apply (lt_div_iff₀ (p.Z_pos i)).2
  rw [p.VZ]
  exact add_lt_add_left (mul_lt_of_lt_one_right (p.hA i) (p.hf i hi).2) _

theorem ratio_lt (hi : i ≠ 0) : p.ratio i < 1 := by
  apply (div_lt_one (p.Z_pos i)).2
  apply lt_of_pow_lt_pow_left₀ 2 (p.Z_pos i).le
  rw [p.Z_sq, lt_div_iff₀ (p.f_pos i)]
  have h := mul_pos (mul_pos (p.hA i) (p.hB i)) (sq_pos_of_pos (sub_pos.mpr (p.hf i hi).2))
  unfold m n leftPair rightPair
  linarith only [h]

end Triangle

end GTRQuarnets
