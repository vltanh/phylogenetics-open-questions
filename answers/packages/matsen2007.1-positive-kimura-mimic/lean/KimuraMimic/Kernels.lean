import KimuraMimic.Defs

/-! Exact continuous-time bridge, including the matrix exponential. -/

namespace KimuraMimic

noncomputable section
open scoped BigOperators

def hadamard : Kernel :=
  !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]

private theorem hadamard_left : hadamard * ((1/4 : ℝ) • hadamard) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem hadamard_right : ((1/4 : ℝ) • hadamard) * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamard, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

def hadamardUnit : (Kernel)ˣ :=
  ⟨hadamard, (1/4 : ℝ) • hadamard, hadamard_left, hadamard_right⟩

def spectral (v : State → ℝ) : Kernel :=
  (hadamardUnit : Kernel) * Matrix.diagonal v * (↑hadamardUnit⁻¹ : Kernel)

private theorem spectral_rate (a b c : ℝ) :
    spectral ![0, -2*(a+c), -2*(b+c), -2*(a+b)] = generator a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spectral, hadamardUnit, hadamard, generator,
      Matrix.mul_apply, Matrix.vecMul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_succ] <;> ring

private theorem spectral_kernel (a b c : ℝ) :
    spectral ![1, a*c, b*c, a*b] = kimura a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spectral, hadamardUnit, hadamard, kimura,
      Matrix.mul_apply, Matrix.vecMul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_succ] <;> ring

private theorem spectral_jc (d : ℝ) :
    spectral ![1, d, d, d] = jukesCantor d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spectral, hadamardUnit, hadamard, jukesCantor,
      Matrix.mul_apply, Matrix.vecMul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_succ] <;> ring

private theorem exp_spectral (v : State → ℝ) :
    NormedSpace.exp (spectral v) = spectral (fun i => Real.exp (v i)) := by
  unfold spectral
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hv : NormedSpace.exp v = fun i => Real.exp (v i) := by
    ext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  rw [hv]

/-- The standard Kimura diagonalization is proved for the actual exponential. -/
theorem generator_exponential (a b c : ℝ) :
    NormedSpace.exp (generator a b c) =
      kimura (Real.exp (-2*a)) (Real.exp (-2*b)) (Real.exp (-2*c)) := by
  rw [← spectral_rate, exp_spectral, ← spectral_kernel]
  congr 1
  ext i
  fin_cases i <;> simp [mul_add, Real.exp_add]

theorem generator_strict {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictRate (generator a b c) := by
  constructor
  · intro i
    fin_cases i <;> simp [generator, Fin.sum_univ_succ] <;> ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [generator] at hij
    all_goals norm_num [generator] <;> assumption

private theorem exp_log_rate {a : ℝ} (ha : 0 < a) :
    Real.exp (-2 * (-Real.log a / 2)) = a := by
  rw [show -2 * (-Real.log a / 2) = Real.log a by ring, Real.exp_log ha]

/-- Three fidelities in (0,1) give strictly positive rates, not just a
stochastic matrix that happens to have positive entries. -/
theorem kimura_strictCT {a b c : ℝ}
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) (hc : 0 < c ∧ c < 1) :
    StrictCT (kimura a b c) := by
  refine ⟨generator (-Real.log a / 2) (-Real.log b / 2) (-Real.log c / 2), ?_, ?_⟩
  · apply generator_strict <;>
      have hla := Real.log_neg ha.1 ha.2 <;>
      have hlb := Real.log_neg hb.1 hb.2 <;>
      have hlc := Real.log_neg hc.1 hc.2 <;> linarith
  · rw [generator_exponential, exp_log_rate ha.1, exp_log_rate hb.1,
      exp_log_rate hc.1]

/-- The target is a genuine positive-time Jukes--Cantor tree. -/
theorem jc_strictCT {d : ℝ} (hd : 0 < d ∧ d < 1) :
    StrictCT (jukesCantor d) := by
  let r : ℝ := -Real.log d / 4
  have hr : 0 < r := by
    have := Real.log_neg hd.1 hd.2
    dsimp [r]
    linarith
  refine ⟨generator r r r, generator_strict hr hr hr, ?_⟩
  rw [← spectral_rate, exp_spectral, ← spectral_jc]
  congr 1
  ext i
  have he : -2*(r+r) = Real.log d := by dsimp [r]; ring
  fin_cases i <;> simp [he, Real.exp_log hd.1]

theorem strictCT_isUnit {M : Kernel} (h : StrictCT M) : IsUnit M := by
  obtain ⟨Q, _, hQ⟩ := h
  rw [← hQ]
  exact Matrix.isUnit_exp Q

theorem kimura_mul_jc (a b c s : ℝ) :
    kimura a b c * jukesCantor (s^2) = kimura (a*s) (b*s) (c*s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kimura, jukesCantor, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem jc_mul_jc (d t : ℝ) :
    jukesCantor d * jukesCantor t = jukesCantor (d*t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [jukesCantor, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem jc_stochastic {d : ℝ} (hd : 0 < d ∧ d < 1) :
    StochasticPositive (jukesCantor d) := by
  constructor
  · intro i j
    by_cases hij : i = j <;> simp [jukesCantor, hij] <;> linarith
  · intro i
    fin_cases i <;> norm_num [jukesCantor, Fin.sum_univ_succ] <;> ring

theorem stochastic_mul {M N : Kernel}
    (hM : StochasticPositive M) (hN : StochasticPositive N) :
    StochasticPositive (M * N) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_pos (fun k _ => mul_pos (hM.1 i k) (hN.1 k j))
      Finset.univ_nonempty
  · intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hN.2, mul_one]
    exact hM.2 i

end
end KimuraMimic
