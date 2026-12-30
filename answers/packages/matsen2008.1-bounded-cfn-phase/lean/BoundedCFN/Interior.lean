import BoundedCFN.Boundary

namespace BoundedCFN
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem relabel_involutive (T : Fin 3) (q : Moments) :
    relabel T (relabel T q) = q := by
  funext j
  fin_cases T <;> fin_cases j <;> simp [relabel]

theorem relabel_zero (T : Fin 3) (q : Moments) : relabel T q 0 = q 0 := by
  fin_cases T <;> simp [relabel]

theorem pair_sign_abs (i : Fin 16) (j : Fin 6) : |pairs i j| = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [pairs,sig1,sig2,sig3,sig4]

theorem four_sign_abs (i : Fin 16) : |fourSign i| = 1 := by
  fin_cases i <;> norm_num [fourSign,sig1,sig2,sig3,sig4]

theorem raw_bump_total (u : Fin 6 → ℝ) (v : ℝ) :
    (∑ i : Fin 16, rawBump u v i) = 0 := by
  norm_num [rawBump,pairs,fourSign,sig1,sig2,sig3,sig4,Fin.sum_univ_succ]
  ring

theorem bump_absolute (d e c : ℝ) (h : Moments) (i : Fin 16) :
    |16*bump d e c h i| ≤ budget d e c h := by
  calc
    |16*bump d e c h i| =
        |(∑ j, alpha e c h j*pairs i j) + beta d e c h*fourSign i| := by
      congr 1
      simp only [bump,rawBump]
      ring
    _ ≤ |∑ j, alpha e c h j*pairs i j| + |beta d e c h*fourSign i| := abs_add_le _ _
    _ ≤ (∑ j, |alpha e c h j*pairs i j|) + |beta d e c h*fourSign i| :=
      add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _
    _ = budget d e c h := by simp [budget,abs_mul,pair_sign_abs,four_sign_abs]

theorem raw_bump_moments (a b c : ℝ) (u : Fin 6 → ℝ) (v : ℝ) (j : Fin 8) :
    (∑ i : Fin 16, rawBump u v i * base (endpoint a b c i) j) =
      liftedMoment (midpoint a b) (halfwidth a b) c u v j := by
  fin_cases j <;>
    norm_num [rawBump,pairs,fourSign,sig1,sig2,sig3,sig4,base,endpoint,
      liftedMoment,Fin.sum_univ_succ]
  all_goals ring

theorem lifted_recovery {d e c : ℝ} (he : e ≠ 0) (hc : c ≠ 0)
    (h : Moments) (h0 : h 0 = 0) :
    liftedMoment d e c (alpha e c h) (beta d e c h) = h := by
  funext j
  fin_cases j <;> simp [liftedMoment,alpha,beta,Fin.sum_univ_succ,h0]
  all_goals field_simp [he,hc] <;> ring

theorem sum_relabel {n : ℕ} (v : Fin n → ℝ) (q : Fin n → Moments)
    (T : Fin 3) (j : Fin 8) :
    (∑ i, v i*relabel T (q i) j) = relabel T (fun k => ∑ i, v i*q i k) j := by
  fin_cases T <;> fin_cases j <;> simp [relabel]

theorem bump_moments {a b c : ℝ} (hab : a < b) (hc : c ≠ 0)
    (T : Fin 3) (h : Moments) (h0 : h 0 = 0) (j : Fin 8) :
    (∑ i : Fin 16, bump (midpoint a b) (halfwidth a b) c (relabel T h) i *
      fourier T (endpoint a b c i) j) = h j := by
  have he : halfwidth a b ≠ 0 := by dsimp [halfwidth]; linarith [hab]
  have hh0 : relabel T h 0 = 0 := by rw [relabel_zero,h0]
  have hrec := lifted_recovery (d := midpoint a b) he hc (relabel T h) hh0
  have hlocal : (fun k => ∑ i : Fin 16,
      bump (midpoint a b) (halfwidth a b) c (relabel T h) i *
        base (endpoint a b c i) k) = relabel T h := by
    funext k
    simp only [bump, raw_bump_moments]
    exact congrFun hrec k
  change (∑ i : Fin 16, bump (midpoint a b) (halfwidth a b) c (relabel T h) i *
    relabel T (base (endpoint a b c i)) j) = h j
  rw [sum_relabel,hlocal,relabel_involutive]

theorem moved_weights_positive {a b c r : ℝ} (hr : r ≤ 1)
    (T : Fin 3) (h : Moments)
    (hb : budget (midpoint a b) (halfwidth a b) c (relabel T h) < r) (i : Fin 16) :
    0 < movedWeights a b c r T h i := by
  have hw := weights_lower hr i
  have hh := (abs_le.mp (bump_absolute (midpoint a b) (halfwidth a b) c
    (relabel T h) i)).1
  dsimp [movedWeights]
  linarith

theorem moved_weights_total (a b c r : ℝ) (T : Fin 3) (h : Moments) :
    (∑ i : Fin 16, movedWeights a b c r T h i) = 1 := by
  simp only [movedWeights,Finset.sum_add_distrib,bump,raw_bump_total,weights_total,add_zero]

theorem moved_moments {a b c r : ℝ} (hab : a < b) (hc : c ≠ 0)
    (hrel : r*(b-a)^2 = c*(a+b)^2-4*a*b)
    (T : Fin 3) (h : Moments) (h0 : h 0 = 0) (j : Fin 8) :
    (∑ i : Fin 16, movedWeights a b c r T h i * fourier T (endpoint a b c i) j) =
      commonPoint a b c r j + h j := by
  simp only [movedWeights,add_mul,Finset.sum_add_distrib]
  rw [witness_formula a b c r hrel T j,bump_moments hab hc T h h0 j]

theorem common_perturbation {a b lo c r : ℝ} (hband : Band a b lo c)
    (hr : r ≤ 1) (hrel : r*(b-a)^2 = c*(a+b)^2-4*a*b)
    (h : Moments) (h0 : h 0 = 0)
    (hb : ∀ T : Fin 3, budget (midpoint a b) (halfwidth a b) c (relabel T h) < r) :
    common a b lo c (fun j => commonPoint a b c r j + h j) := by
  have hc : c ≠ 0 := ne_of_gt (lt_of_lt_of_le hband.2.2.2.1 hband.2.2.2.2.1)
  intro T
  refine ⟨16,movedWeights a b c r T h,endpoint a b c,
    fun i => (moved_weights_positive hr T h (hb T) i).le,
    moved_weights_total a b c r T h,endpoint_admissible hband,?_⟩
  intro j
  exact (moved_moments hband.2.1 hc hrel T h h0 j).symm

theorem alpha_bound {e c eps : ℝ} (he : 0 < e) (hc : 0 < c)
    (h : Moments) (hh : ∀ j : Fin 8, j ≠ 0 → |h j| ≤ eps) :
    (∑ j, |alpha e c h j|) ≤ eps*(2+4/c)/e^2 := by
  have he2 : 0 < e^2 := sq_pos_of_pos he
  have hce2 : 0 < c*e^2 := mul_pos hc he2
  have h1 := div_le_div_of_nonneg_right (hh 1 (by decide)) he2.le
  have h2 := div_le_div_of_nonneg_right (hh 2 (by decide)) hce2.le
  have h3 := div_le_div_of_nonneg_right (hh 3 (by decide)) hce2.le
  have h4 := div_le_div_of_nonneg_right (hh 4 (by decide)) hce2.le
  have h5 := div_le_div_of_nonneg_right (hh 5 (by decide)) hce2.le
  have h6 := div_le_div_of_nonneg_right (hh 6 (by decide)) he2.le
  have heq : 2*(eps/e^2)+4*(eps/(c*e^2)) = eps*(2+4/c)/e^2 := by
    field_simp [ne_of_gt he,ne_of_gt hc] <;> ring
  rw [← heq]
  norm_num [alpha,Fin.sum_univ_succ,abs_div,abs_of_pos he2,abs_of_pos hce2]
  linarith

theorem budget_bound {d e c eps : ℝ} (he : 0 < e) (hc : 0 < c)
    (h : Moments) (hh : ∀ j : Fin 8, j ≠ 0 → |h j| ≤ eps) :
    budget d e c h ≤ eps*(1+(d^2+e^2)*(2+4/c))/e^4 := by
  let A := ∑ j, |alpha e c h j|
  have he2 : 0 < e^2 := sq_pos_of_pos he
  have he4 : 0 < e^4 := pow_pos he 4
  have hA : A ≤ eps*(2+4/c)/e^2 := alpha_bound he hc h hh
  have hds : 0 ≤ d^2*e^2 := by positivity
  have hsum : |∑ j, alpha e c h j| ≤ A := Finset.abs_sum_le_sum_abs _ _
  have hbeta : |beta d e c h| ≤ (eps+d^2*e^2*A)/e^4 := by
    rw [beta,abs_div,abs_of_pos he4]
    apply div_le_div_of_nonneg_right _ he4.le
    calc
      |h 7-d^2*e^2*(∑ j,alpha e c h j)| ≤
          |h 7|+|d^2*e^2*(∑ j,alpha e c h j)| := by
            simpa only [sub_zero,zero_sub,abs_neg] using
              (abs_sub_le (h 7) 0 (d^2*e^2*(∑ j,alpha e c h j)))
      _ = |h 7|+d^2*e^2*|∑ j,alpha e c h j| := by
        rw [abs_mul,abs_of_nonneg hds]
      _ ≤ eps+d^2*e^2*A := add_le_add (hh 7 (by decide))
        (mul_le_mul_of_nonneg_left hsum hds)
  calc
    budget d e c h ≤ A+(eps+d^2*e^2*A)/e^4 := add_le_add_right hbeta A
    _ ≤ eps*(2+4/c)/e^2+(eps+d^2*e^2*(eps*(2+4/c)/e^2))/e^4 := by
      exact add_le_add hA (div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left hA hds) eps) he4.le)
    _ = eps*(1+(d^2+e^2)*(2+4/c))/e^4 := by
      field_simp [ne_of_gt he,ne_of_gt hc]
      ring

theorem common_cube {a b lo c eps : ℝ} (hband : Band a b lo c)
    (hth : 4*a*b < c*(a+b)^2) (heps : 0 ≤ eps)
    (hradius : eps*cubeConstant a b c < uniformShare a b c)
    (h : Moments) (h0 : h 0 = 0)
    (hh : ∀ j : Fin 8, j ≠ 0 → |h j| ≤ eps) :
    common a b lo c (fun j => commonPoint a b c (uniformShare a b c) j+h j) := by
  have he : 0 < halfwidth a b := by dsimp [halfwidth]; linarith [hband.2.1]
  have hc : 0 < c := lt_of_lt_of_le hband.2.2.2.1 hband.2.2.2.2.1
  have hr := share_bounds hband hth.le
  apply common_perturbation hband hr.2.le (share_identity c hband.2.1) h h0
  intro T
  have hhT : ∀ j : Fin 8, j ≠ 0 → |relabel T h j| ≤ eps := by
    intro j hj
    fin_cases T <;> fin_cases j <;> norm_num [relabel] at * <;> aesop
  have hB := budget_bound (d := midpoint a b) he hc (relabel T h) hhT
  have heq : eps*(1+(midpoint a b^2+halfwidth a b^2)*(2+4/c))/halfwidth a b^4 =
      eps*cubeConstant a b c := by dsimp [cubeConstant]; ring
  rw [heq] at hB
  exact lt_of_le_of_lt hB hradius

theorem cube_constant_positive {a b lo c : ℝ} (hband : Band a b lo c) :
    0 < cubeConstant a b c := by
  have he : 0 < halfwidth a b := by dsimp [halfwidth]; linarith [hband.2.1]
  have hc : 0 < c := lt_of_lt_of_le hband.2.2.2.1 hband.2.2.2.2.1
  dsimp [cubeConstant]
  positivity

theorem explicit_common_cube {a b lo c : ℝ} (hband : Band a b lo c)
    (hth : 4*a*b < c*(a+b)^2) :
    0 < uniformShare a b c / (2*cubeConstant a b c) ∧
    ∀ h : Moments, h 0 = 0 →
      (∀ j : Fin 8, j ≠ 0 → |h j| ≤ uniformShare a b c / (2*cubeConstant a b c)) →
      common a b lo c (fun j => commonPoint a b c (uniformShare a b c) j+h j) := by
  have hK := cube_constant_positive hband
  have hr := share_positive hband.2.1 hth
  have heps : 0 < uniformShare a b c / (2*cubeConstant a b c) := by positivity
  refine ⟨heps,?_⟩
  intro h h0 hh
  apply common_cube hband hth heps.le _ h h0 hh
  have heq : uniformShare a b c/(2*cubeConstant a b c)*cubeConstant a b c =
      uniformShare a b c/2 := by field_simp [ne_of_gt hK] <;> ring
  rw [heq]
  linarith

end BoundedCFN
