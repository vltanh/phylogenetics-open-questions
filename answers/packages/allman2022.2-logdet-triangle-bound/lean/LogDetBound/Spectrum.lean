module

public import LogDetBound.Projectors
public import LogDetBound.Clock

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix NormedSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exp_eigenmatrix (M P : Mat ι) (x : ℝ) (h : M * P = x • P) :
    exp M * P = Real.exp x • P := by
  have hs : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • x ^ n) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ,exp_eq_tsum ℝ]
    exact (expSeries_summable' (𝕂 := ℝ) x).hasSum
  have hp (n : ℕ) : M ^ n * P = x ^ n • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Matrix.mul_assoc,h,Matrix.mul_smul,ih,smul_smul,← pow_succ']
  let L : Mat ι →ₗ[ℝ] Mat ι :=
    { toFun := fun N => N * P
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun _ _ => Matrix.smul_mul _ _ _ }
  have he := (exp_series M).map L L.continuous_of_finiteDimensional
  have ht : (L ∘ (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n)) =
      fun n : ℕ => ((n.factorial : ℝ)⁻¹ • x ^ n) • P := by
    funext n
    change ((n.factorial : ℝ)⁻¹ • M ^ n) * P = _
    rw [Matrix.smul_mul,hp,smul_smul,smul_eq_mul]
  rw [ht] at he
  exact he.unique (hs.smul_const P)

theorem exp_generator (i j : ι) (h : i ≠ j) (e t : ℝ) :
    exp (t • generator i j e) = kernel i j (Real.exp (-t)) (Real.exp (-e*t)) := by
  obtain ⟨h₁,h₂,h₃⟩ := generator_action i j h e
  have hu := exp_eigenmatrix (t • generator i j e) (meanProj ι) 0
    (by rw [Matrix.smul_mul,h₁,smul_zero,zero_smul])
  have hf := exp_eigenmatrix (t • generator i j e) (fastProj i j) (-t)
    (by rw [Matrix.smul_mul,h₂,smul_smul,mul_neg_one])
  have hs := exp_eigenmatrix (t • generator i j e) (slowProj i j) (-e*t)
    (by rw [Matrix.smul_mul,h₃,smul_smul,mul_comm])
  have hsum : meanProj ι + fastProj i j + slowProj i j = 1 := by
    simpa only [kernel,one_smul] using kernel_sum i j
  have hi := congrArg ((exp (t • generator i j e)) * ·) hsum
  rw [Matrix.mul_add,Matrix.mul_add,hu,hf,hs,Real.exp_zero,one_smul,Matrix.mul_one] at hi
  exact hi.symm

theorem pair_modes (m : ℕ) (i j : ι) (h : i ≠ j) (e : ℝ) (he : 0 < e)
    (R : Rate ι) (hp : R.π = uniform ι) (hg : R.Q = (scale m e)⁻¹ • generator i j e)
    (t : ℝ) : pairSite R (scale m e * t / 2) =
      (Fintype.card ι : ℝ)⁻¹ • kernel i j (Real.exp (-t)) (Real.exp (-e*t)) := by
  have hs : 0 < scale m e := by unfold scale;positivity
  have ht (u : ℝ) : (transition R u)ᵀ = transition R u := by
    rw [transition,← Matrix.exp_transpose,hg,transpose_smul,transpose_smul,generator_symmetry]
  have hd : diagonal R.π = (Fintype.card ι : ℝ)⁻¹ • (1 : Mat ι) := by
    rw [hp,uniform,Matrix.diagonal_smul,show unitVector ι = (fun _ => 1) from rfl,Matrix.diagonal_one]
  rw [pairSite,ht,hd,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← transition_compose]
  rw [show scale m e * t / 2 + scale m e * t / 2 = scale m e * t by ring]
  rw [transition,hg,smul_smul,show scale m e * t * (scale m e)⁻¹ = t by field_simp,
    exp_generator i j h]

theorem ratio_modes (m : ℕ) (hk : Fintype.card ι = m+2) (i j : ι) (h : i ≠ j)
    (x y : ℝ) (hy : 0 < y) :
    ratio (diagonal (uniform ι)) ((Fintype.card ι : ℝ)⁻¹ • kernel i j x y) = x * y ^ m := by
  have : Nonempty ι := ⟨i⟩
  have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [ratio,uniform,Matrix.diagonal_smul,show unitVector ι = (fun _ => 1) from rfl,Matrix.diagonal_one,
    Matrix.det_smul,Matrix.det_smul,Matrix.det_one,kernel_det m hk i j h x y hy]
  field_simp

end

end LogDetBound
