import NeighborConditioning.Spectral

/-! Finite-dimensional NNLS certificates used by the rational checker.
These results concern the actual sum-of-squares objective, not a surrogate.
All hypotheses (feasibility, KKT, inverse, or lower curvature) are explicit.
-/
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace NeighborConditioning.Certificates

variable {I J : Type*} [Fintype I] [Fintype J]

def sqNorm (x : I → ℝ) : ℝ := ∑ i, x i ^ 2
def loss (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) : ℝ :=
  sqNorm (M.mulVec w - d) / 2
def gradient (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) : I → ℝ :=
  M.transpose.mulVec (M.mulVec w - d)
def feasible (w : I → ℝ) : Prop := ∀ i, 0 ≤ w i
def kkt (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) : Prop :=
  feasible w ∧ feasible (gradient M d w) ∧ ∀ i, w i * gradient M d w i = 0
def dualGap (M : Matrix J I ℝ) (d : J → ℝ) (w : I → ℝ) (y : J → ℝ) : ℝ :=
  loss M d w + sqNorm y / 2 + d ⬝ᵥ y
def columnSq (M : Matrix J I ℝ) (i : I) : ℝ := ∑ j, M j i ^ 2

theorem sqNorm_nonneg (x : I → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sqNorm_sub (x y : I → ℝ) :
    sqNorm (x-y) = sqNorm x + sqNorm y - 2*(x ⬝ᵥ y) := by
  unfold sqNorm dotProduct
  simp only [Pi.sub_apply]
  have h : ∀ i, (x i-y i)^2 = x i^2 + y i^2 - 2*(x i*y i) := by intro i; ring
  simp_rw [h]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem sqNorm_sub_comm (x y : I → ℝ) : sqNorm (x-y) = sqNorm (y-x) := by
  rw [sqNorm_sub, sqNorm_sub, dotProduct_comm x y]
  ring

theorem dot_sq_le (x y : I → ℝ) : (x ⬝ᵥ y)^2 ≤ sqNorm x * sqNorm y := by
  simpa only [dotProduct, sqNorm] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

theorem dot_nonneg {x y : I → ℝ} (hx : feasible x) (hy : feasible y) :
    0 ≤ x ⬝ᵥ y := Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hy i))

theorem primal_dual_identity (M : Matrix J I ℝ) (d : J → ℝ)
    (w : I → ℝ) (y : J → ℝ) :
    dualGap M d w y = sqNorm (M.mulVec w - d - y) / 2 + w ⬝ᵥ M.transpose.mulVec y := by
  rw [sqNorm_sub]
  rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm y (M.mulVec w)]
  simp only [sub_dotProduct]
  unfold dualGap loss
  ring

theorem weak_duality (M : Matrix J I ℝ) (d : J → ℝ)
    {w : I → ℝ} {y : J → ℝ} (hw : feasible w)
    (hy : feasible (M.transpose.mulVec y)) : 0 ≤ dualGap M d w y := by
  rw [primal_dual_identity]
  exact add_nonneg (div_nonneg (sqNorm_nonneg _) (by norm_num)) (dot_nonneg hw hy)

theorem loss_difference (M : Matrix J I ℝ) (d : J → ℝ) (w z : I → ℝ) :
    loss M d z - loss M d w =
      gradient M d w ⬝ᵥ (z-w) + sqNorm (M.mulVec (z-w)) / 2 := by
  have he : M.mulVec z - d = (M.mulVec w - d) - (-M.mulVec (z-w)) := by
    rw [Matrix.mulVec_sub]
    ext j
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  unfold loss
  rw [he, sqNorm_sub]
  have hn : sqNorm (-M.mulVec (z-w)) = sqNorm (M.mulVec (z-w)) := by
    simp [sqNorm]
  rw [hn, dotProduct_neg]
  unfold gradient
  rw [dotProduct_comm (M.transpose.mulVec _) (z-w), Matrix.dotProduct_transpose_mulVec]
  ring

theorem kkt_dot_nonneg (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : feasible z) :
    0 ≤ gradient M d w ⬝ᵥ (z-w) := by
  unfold dotProduct
  apply Finset.sum_nonneg
  intro i _
  have hgi := hw.2.1 i
  have hzi := hz i
  have hcomp := hw.2.2 i
  have hprod := mul_nonneg hgi hzi
  simp only [Pi.sub_apply]
  nlinarith

theorem kkt_optimal (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : feasible z) :
    loss M d w + sqNorm (M.mulVec (z-w))/2 ≤ loss M d z := by
  have h := loss_difference M d w z
  have hg := kkt_dot_nonneg M d hw hz
  linarith

theorem objective_gap_bound (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hz : feasible z)
    (hy : feasible (M.transpose.mulVec y)) :
    loss M d w - loss M d z ≤ dualGap M d w y := by
  have h := weak_duality M d hz hy
  unfold dualGap at *
  linarith

theorem fitted_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) :
    sqNorm (M.mulVec (w-z)) ≤ 2 * dualGap M d w y := by
  have ho := kkt_optimal M d hz hw
  have hg := objective_gap_bound M d hz.1 hy (w := w)
  linarith

theorem coefficient_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} {mu : ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y))
    (hcurv : ∀ h : I → ℝ, mu * sqNorm h ≤ sqNorm (M.mulVec h)) :
    mu * sqNorm (w-z) ≤ 2 * dualGap M d w y := by
  exact le_trans (hcurv _) (fitted_error_certificate M d hw hz hy)

theorem fitted_nonexpansive (M : Matrix J I ℝ) (d e : J → ℝ)
    {w z : I → ℝ} (hw : kkt M d w) (hz : kkt M e z) :
    sqNorm (M.mulVec (w-z)) ≤ sqNorm (d-e) := by
  have h₁ := kkt_dot_nonneg M d hw hz.1
  have h₂ := kkt_dot_nonneg M e hz hw.1
  have hneg : z-w = -(w-z) := by
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [hneg, dotProduct_neg] at h₁
  have hg : (gradient M d w - gradient M e z) ⬝ᵥ (w-z) ≤ 0 := by
    rw [sub_dotProduct]
    linarith
  have hgrad : gradient M d w - gradient M e z =
      M.transpose.mulVec (M.mulVec (w-z) - (d-e)) := by
    unfold gradient
    rw [← Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_sub]
    ext j
    simp only [Pi.sub_apply]
    ring
  rw [hgrad, dotProduct_comm _ (w-z), Matrix.dotProduct_transpose_mulVec,
    sub_dotProduct] at hg
  have hself : M.mulVec (w-z) ⬝ᵥ M.mulVec (w-z) =
      sqNorm (M.mulVec (w-z)) := by
    simp only [dotProduct, sqNorm, pow_two]
  rw [hself] at hg
  have hX := sqNorm_nonneg (M.mulVec (w-z))
  have hD := sqNorm_nonneg (d-e)
  have hdot : sqNorm (M.mulVec (w-z)) ≤ (d-e) ⬝ᵥ M.mulVec (w-z) := by
    linarith
  have hdot_nonneg := le_trans hX hdot
  have hsq := (sq_le_sq₀ hX hdot_nonneg).2 hdot
  have hcs := dot_sq_le (d-e) (M.mulVec (w-z))
  have hprod : sqNorm (M.mulVec (w-z)) * sqNorm (M.mulVec (w-z)) ≤
      sqNorm (d-e) * sqNorm (M.mulVec (w-z)) := by
    nlinarith
  by_cases hzero : sqNorm (M.mulVec (w-z)) = 0
  · simpa only [hzero] using hD
  · have hpos : 0 < sqNorm (M.mulVec (w-z)) :=
      lt_of_le_of_ne hX (Ne.symm hzero)
    exact (mul_le_mul_iff_left₀ hpos).mp hprod

theorem coefficient_stability (M : Matrix J I ℝ) (d e : J → ℝ)
    {w z : I → ℝ} {mu : ℝ} (hw : kkt M d w) (hz : kkt M e z)
    (hcurv : ∀ h : I → ℝ, mu * sqNorm h ≤ sqNorm (M.mulVec h)) :
    mu * sqNorm (w-z) ≤ sqNorm (d-e) :=
  le_trans (hcurv _) (fitted_nonexpansive M d e hw hz)

theorem dual_error_certificate (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) :
    sqNorm (y - (M.mulVec z-d)) ≤ 2 * dualGap M d w y := by
  have ho := kkt_optimal M d hz hw
  have hfit := sqNorm_nonneg (M.mulVec (w-z))
  have hdot := dot_nonneg hz.1 hy
  have hid := primal_dual_identity M d z y
  rw [sqNorm_sub_comm y (M.mulVec z-d)]
  unfold dualGap at *
  linarith

theorem safe_screen (M : Matrix J I ℝ) (d : J → ℝ)
    {w z : I → ℝ} {y : J → ℝ} (hw : feasible w) (hz : kkt M d z)
    (hy : feasible (M.transpose.mulVec y)) (i : I)
    (hs : 0 < M.transpose.mulVec y i)
    (hstrict : 2 * dualGap M d w y * columnSq M i < (M.transpose.mulVec y i)^2) :
    z i = 0 := by
  by_contra hne
  have hgzero : gradient M d z i = 0 := (mul_eq_zero.mp (hz.2.2 i)).resolve_left hne
  have hbound := dual_error_certificate M d hw hz hy
  have hcol : 0 ≤ columnSq M i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hcs := dot_sq_le (fun j => M j i) (y-(M.mulVec z-d))
  have heq : ((fun j => M j i) ⬝ᵥ (y-(M.mulVec z-d))) = M.transpose.mulVec y i := by
    change M.transpose.mulVec (y-(M.mulVec z-d)) i = _
    rw [Matrix.mulVec_sub]
    change M.transpose.mulVec y i - gradient M d z i = _
    rw [hgzero, sub_zero]
  rw [heq] at hcs
  change (M.transpose.mulVec y i)^2 ≤ columnSq M i * sqNorm (y-(M.mulVec z-d)) at hcs
  have hm := mul_le_mul_of_nonneg_left hbound hcol
  nlinarith

theorem inverse_dual_feasible {K : Type*} [Fintype K] [DecidableEq K]
    (M N : Matrix K K ℝ) (hNM : N*M=1) (s : K → ℝ) (hs : feasible s) :
    M.transpose.mulVec (N.transpose.mulVec s) = s ∧
      feasible (M.transpose.mulVec (N.transpose.mulVec s)) := by
  have hprod : M.transpose * N.transpose = 1 := by
    rw [← Matrix.transpose_mul, hNM, Matrix.transpose_one]
  have heq : M.transpose.mulVec (N.transpose.mulVec s) = s := by
    rw [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]
  exact ⟨heq, by rw [heq]; exact hs⟩

theorem circular_dual_feasible {n : ℕ} (hn : 0 < n)
    (s : Pair n → ℝ) (hs : feasible s) :
    (realA n).transpose.mulVec ((realB n).transpose.mulVec s) = s ∧
      feasible ((realA n).transpose.mulVec ((realB n).transpose.mulVec s)) :=
  inverse_dual_feasible (realA n) (realB n) (realB_mul_realA hn) s hs

/-! The real NNLS vectors are explicitly embedded in complex Euclidean
space.  This supplies the analytic bridge from the concrete spectrum;
no lower-curvature assumption is required in the circular corollaries. -/

def complexVec (x : I → ℝ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => (x i : ℂ))

theorem complexVec_sq_norm (x : I → ℝ) : ‖complexVec x‖ ^ 2 = sqNorm x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [complexVec, PiLp.toLp_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, sqNorm]

theorem circular_inverse_energy (n : ℕ) (x : Pair n → ℝ) :
    sqNorm ((realB n).mulVec x) ≤ ‖B n‖ ^ 2 * sqNorm x := by
  have hvec : (EuclideanSpace.equiv (Pair n) ℂ).symm
      ((B n).mulVec (complexVec x)) = complexVec ((realB n).mulVec x) := by
    apply (EuclideanSpace.equiv (Pair n) ℂ).injective
    funext p
    change (∑ q : Pair n, B n p q * (x q : ℂ)) =
      ((∑ q : Pair n, realB n p q * x q : ℝ) : ℂ)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, ofReal_realB]
  have hbound := Matrix.l2_opNorm_mulVec (B n) (complexVec x)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hbound
  simpa only [hvec, mul_pow, complexVec_sq_norm] using hsq

theorem circular_lower_energy {n : ℕ} (hn : 0 < n) (x : Pair n → ℝ) :
    sqNorm x ≤ ‖B n‖ ^ 2 * sqNorm ((realA n).mulVec x) := by
  have h := circular_inverse_energy n ((realA n).mulVec x)
  rw [Matrix.mulVec_mulVec, realB_mul_realA hn, Matrix.one_mulVec] at h
  exact h

theorem circular_coefficient_error {n : ℕ} (hn : 0 < n) (d : Pair n → ℝ)
    {w z y : Pair n → ℝ} (hw : feasible w) (hz : kkt (realA n) d z)
    (hy : feasible ((realA n).transpose.mulVec y)) :
    sqNorm (w-z) ≤ 2 * ‖B n‖ ^ 2 * dualGap (realA n) d w y := by
  have he := circular_lower_energy hn (w-z)
  have hf := fitted_error_certificate (realA n) d hw hz hy
  have hm := mul_le_mul_of_nonneg_left hf (sq_nonneg ‖B n‖)
  nlinarith

theorem circular_coefficient_stability {n : ℕ} (hn : 0 < n)
    (d e : Pair n → ℝ) {w z : Pair n → ℝ}
    (hw : kkt (realA n) d w) (hz : kkt (realA n) e z) :
    sqNorm (w-z) ≤ ‖B n‖ ^ 2 * sqNorm (d-e) := by
  exact le_trans (circular_lower_energy hn (w-z))
    (mul_le_mul_of_nonneg_left (fitted_nonexpansive (realA n) d e hw hz)
      (sq_nonneg ‖B n‖))

end NeighborConditioning.Certificates
