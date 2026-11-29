module

public import F81Alignment.GTRGenerator
public import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
open scoped BigOperators NNReal Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

namespace GTRAlignment.K2P

def uniform : Frequencies where
  prob := fun _ => 1 / 4
  positive := fun _ => by norm_num
  total := by norm_num [Fin.sum_univ_succ]

def rates : RateMatrix :=
  ![![-1027, 1, 1025, 1], ![1, -1027, 1, 1025],
    ![1025, 1, -1027, 1], ![1, 1025, 1, -1027]]

def generator : Generator where
  freq := uniform
  rate := rates
  offdiag := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num [rates] at *
  row_sum := by
    intro a
    fin_cases a <;> norm_num [rates, Fin.sum_univ_succ]
  reversible := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [uniform, rates]

/-- Every exchangeability is strictly positive in this finite counterexample. -/
theorem rates_positive (a b : State) (hab : a ≠ b) : 0 < generator.rate a b := by
  fin_cases a <;> fin_cases b <;> norm_num [generator, rates] at *

def model : ReversibleSemigroup := generator.toSemigroup

theorem freq_uniform (a : State) : model.freq.prob a = 1 / 4 := rfl

def hadamard : RateMatrix :=
  ![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]]

def transform : RateMatrixˣ where
  val := hadamard
  inv := (1 / 4 : ℝ) • hadamard
  val_inv := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [hadamard, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_succ]
  inv_val := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [hadamard, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        Fin.sum_univ_succ]

def eigenvalues (t : ℝ≥0) : State → ℝ :=
  ![0, -4 * (t : ℝ), -2052 * (t : ℝ), -2052 * (t : ℝ)]

theorem spectral (t : ℝ≥0) :
    (t : ℝ) • generator.rate =
      (transform : RateMatrix) * Matrix.diagonal (eigenvalues t) *
        ((transform⁻¹ : RateMatrixˣ) : RateMatrix) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [generator, rates, transform, hadamard, eigenvalues, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.diagonal, Fin.sum_univ_succ] <;> ring

/-- The matrix exponential is diagonalized over an explicit invertible matrix. -/
theorem kernel_matrix (t : ℝ≥0) :
    model.kernel t = hadamard * Matrix.diagonal
      ![1, Real.exp (-4 * (t : ℝ)), Real.exp (-2052 * (t : ℝ)),
        Real.exp (-2052 * (t : ℝ))] * ((1 / 4 : ℝ) • hadamard) := by
  have hd : NormedSpace.exp (eigenvalues t) =
      ![1, Real.exp (-4 * (t : ℝ)), Real.exp (-2052 * (t : ℝ)),
        Real.exp (-2052 * (t : ℝ))] := by
    ext a
    fin_cases a <;> simp [eigenvalues, Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  change NormedSpace.exp ((t : ℝ) • generator.rate) = _
  rw [spectral, Matrix.exp_units_conj, Matrix.exp_diagonal, hd]
  rfl

theorem kernel_diagonal (t : ℝ≥0) (a : State) :
    model.kernel t a a =
      (1 + Real.exp (-4 * (t : ℝ)) + 2 * Real.exp (-2052 * (t : ℝ))) / 4 := by
  rw [kernel_matrix]
  fin_cases a <;>
    norm_num [hadamard, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal,
      Fin.sum_univ_succ] <;> ring

theorem kernel_AG (t : ℝ≥0) :
    model.kernel t 0 2 =
      (1 + Real.exp (-4 * (t : ℝ)) - 2 * Real.exp (-2052 * (t : ℝ))) / 4 := by
  rw [kernel_matrix]
  norm_num [hadamard, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal,
    Fin.sum_univ_succ]
  ring

theorem kernel_CT (t : ℝ≥0) :
    model.kernel t 1 3 =
      (1 + Real.exp (-4 * (t : ℝ)) - 2 * Real.exp (-2052 * (t : ℝ))) / 4 := by
  rw [kernel_matrix]
  norm_num [hadamard, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal,
    Fin.sum_univ_succ]
  ring

def central : ℝ≥0 := ⟨1 / 256, by norm_num⟩
def pendant : ℝ≥0 := ⟨1 / (256 * 2052), by norm_num⟩

theorem central_pos : 0 < central := by norm_num [central]
theorem pendant_pos : 0 < pendant := by norm_num [pendant]

theorem fast_central_upper : Real.exp (-2052 * (central : ℝ)) ≤ 1 / 256 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlarge : (256 : ℝ) ≤ Real.exp 8 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 8
    have he : Real.exp 8 = Real.exp 1 ^ 8 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_natCast_mul 8 (1 : ℝ)
    rw [he]
    norm_num at h ⊢
    exact h
  have hinv : Real.exp (-8) ≤ 1 / 256 := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos 8) (by norm_num)).2 hlarge
  exact (Real.exp_le_exp.mpr (by norm_num [central])).trans hinv

theorem slow_central_lower : 63 / 64 ≤ Real.exp (-4 * (central : ℝ)) := by
  have h := Real.add_one_le_exp (-4 * (central : ℝ))
  norm_num [central] at h ⊢
  exact h

theorem transition_AG_lower : 253 / 512 ≤ model.kernel central 0 2 := by
  rw [kernel_AG]
  linarith [slow_central_lower, fast_central_upper]

theorem transition_CT_lower : 253 / 512 ≤ model.kernel central 1 3 := by
  rw [kernel_CT]
  linarith [slow_central_lower, fast_central_upper]

theorem diagonal_lower (a : State) : 255 / 256 ≤ model.kernel pendant a a := by
  rw [kernel_diagonal]
  have hfast : 255 / 256 ≤ Real.exp (-2052 * (pendant : ℝ)) := by
    have h := Real.add_one_le_exp (-2052 * (pendant : ℝ))
    norm_num [pendant] at h ⊢
    exact h
  have hslow : Real.exp (-2052 * (pendant : ℝ)) ≤
      Real.exp (-4 * (pendant : ℝ)) :=
    Real.exp_le_exp.mpr (by norm_num [pendant])
  have hone : Real.exp (-2052 * (pendant : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num [pendant])
  linarith

end GTRAlignment.K2P
