module
public import YuleFit.RateTensors
public import YuleFit.PolynomialBounds
@[expose] public noncomputable section
namespace YuleFit
open scoped Topology
open Filter

lemma rate_tensor_bounds (q : ℝ × ℝ) (k : ℕ) (D : ℝ) (hD : 1 ≤ D)
    (bscale : ∀ i, ‖coordinateScale q i‖ ≤ D)
    (bscale2 : ∀ i, ‖coordinateScale2 q i‖ ≤ D)
    (bscale3 : ∀ i, ‖coordinateScale3 q i‖ ≤ D)
    (bl1 : ∀ i, ‖logPartial (parameterCoordinates q) k i‖ ≤ D*(k+1:ℝ))
    (bl2 : ∀ i j, ‖logSecond (parameterCoordinates q) k i j‖ ≤ D*(k+1:ℝ)^2)
    (bl3 : ∀ i j l, ‖logThird (parameterCoordinates q) k i j l‖ ≤ D*(k+1:ℝ)^3) :
    (∀ i, ‖rateScore q.1 q.2 k i‖ ≤ D^2*(k+1:ℝ)) ∧
    (∀ i j, ‖rateHessian q k i j‖ ≤ (2*D^3)*(k+1:ℝ)^2) ∧
    (∀ i j l, ‖rateThird q k i j l‖ ≤ (5*D^4)*(k+1:ℝ)^3) := by
  have d0 : 0 ≤ D := zero_le_one.trans hD
  have s1 (i) : ‖coordinateScale q i‖ ≤ D*(k+1:ℝ)^0 := by simpa using bscale i
  have s2 (i) : ‖coordinateScale2 q i‖ ≤ D*(k+1:ℝ)^0 := by simpa using bscale2 i
  have s3 (i) : ‖coordinateScale3 q i‖ ≤ D*(k+1:ℝ)^0 := by simpa using bscale3 i
  have δ (i j) : ‖indexDelta i j‖ ≤ D*(k+1:ℝ)^0 := by
    simpa using (index_delta_norm_le i j).trans hD
  have p1 (i) : ‖logPartial (parameterCoordinates q) k i‖ ≤ D*(k+1:ℝ)^1 := by simpa using bl1 i
  have prod3 {x y z : ℝ} {r s u : ℕ}
      (bx : ‖x‖ ≤ D*(k+1:ℝ)^r) (byy : ‖y‖ ≤ D*(k+1:ℝ)^s) (bz : ‖z‖ ≤ D*(k+1:ℝ)^u) :
      ‖x*y*z‖ ≤ D^3*(k+1:ℝ)^(r+s+u) := by
    have h := polynomial_product_bound k (r+s) u (x*y) z (D*D) D (by positivity)
      (polynomial_product_bound k r s x y D D d0 bx byy) bz
    simpa only [pow_succ,pow_zero,one_mul] using h
  have prod4 {x y z w : ℝ} {r s u v : ℕ}
      (bx : ‖x‖ ≤ D*(k+1:ℝ)^r) (byy : ‖y‖ ≤ D*(k+1:ℝ)^s)
      (bz : ‖z‖ ≤ D*(k+1:ℝ)^u) (bw : ‖w‖ ≤ D*(k+1:ℝ)^v) :
      ‖x*y*z*w‖ ≤ D^4*(k+1:ℝ)^(r+s+u+v) := by
    have h := polynomial_product_bound k (r+s+u) v (x*y*z) w (D^3) D (by positivity) (prod3 bx byy bz) bw
    simpa only [pow_succ] using h
  refine ⟨fun i => ?_,fun i j => ?_,fun i j l => ?_⟩
  · rw [rate_score_as_scaled_raw]
    have h := polynomial_product_bound k 0 1 _ _ D D d0 (s1 i) (p1 i)
    simpa only [Nat.zero_add,pow_one,pow_two] using h
  · have t1 := prod3 (s1 i) (s1 j) (bl2 i j)
    have t2 := polynomial_bound_raise k 1 2 (by positivity : 0 ≤ D^3) (prod3 (δ i j) (s2 j) (p1 j)) (by norm_num)
    have h := polynomial_add_bound k 2 _ _ (D^3) (D^3) t1 t2
    simpa only [rateHessian,two_mul] using h
  · have t1 := prod4 (s1 j) (s1 l) (s1 i) (bl3 i j l)
    have t2 := polynomial_bound_raise k 2 3 (by positivity : 0 ≤ D^4) (prod4 (δ i j) (s2 j) (s1 l) (bl2 j l)) (by norm_num)
    have t3 := polynomial_bound_raise k 2 3 (by positivity : 0 ≤ D^4) (prod4 (δ i l) (s1 j) (s2 l) (bl2 j l)) (by norm_num)
    have t4 := polynomial_bound_raise k 1 3 (by positivity : 0 ≤ D^4) (prod4 (δ j l) (δ i l) (s3 l) (p1 l)) (by norm_num)
    have t5 := polynomial_bound_raise k 2 3 (by positivity : 0 ≤ D^4) (prod4 (δ j l) (s2 l) (s1 i) (bl2 i l)) (by norm_num)
    have h := polynomial_add_bound k 3 _ _ (D^4+D^4+D^4+D^4) (D^4)
      (polynomial_add_bound k 3 _ _ (D^4+D^4+D^4) (D^4)
        (polynomial_add_bound k 3 _ _ (D^4+D^4) (D^4)
          (polynomial_add_bound k 3 _ _ (D^4) (D^4) t1 t2) t3) t4) t5
    convert h using 1
    · unfold rateThird; rfl
    · ring

end YuleFit
