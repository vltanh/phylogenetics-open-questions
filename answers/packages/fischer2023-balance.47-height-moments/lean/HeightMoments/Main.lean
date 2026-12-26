module

public import HeightMoments.Frontier
public import HeightMoments.Tails
import all HeightMoments.Defs

public noncomputable section
namespace HeightMoments
open scoped BigOperators Matrix

private theorem size_cases (n : ℕ) (hn : 1 ≤ n) : n=1 ∨ 2 ≤ n := by omega

private instance : IsEmpty (State 1) := ⟨fun v => by
  obtain ⟨j,hj,_⟩ := v.property.2
  have hi := j.isLt
  omega⟩

private theorem adjugate_one_series (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    R M n = ∑ h ∈ Finset.range (n-1), (Q M n)^h := by
  simpa [R] using adjugate_geometric M n hn 1

theorem height_determinant (M : Model) (n : ℕ) (hn : 1 ≤ n) (z : ℚ) :
    pgf M n z = (border M n z).det := by
  rcases size_cases n hn with rfl | hn'
  · rw [border_algebra]
    simp [pgf,rowSum,average,allTrees,total,Tree.height,Tree.weight]
  · rw [pgf_as_tail_sum M n hn, border_geometric M n hn' z]
    congr 1
    apply congrArg (fun x : ℚ => (z-1)*x)
    rw [← rowSumLinear_apply, map_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [partition_tail M n h hn', smul_pow,map_smul]
    simp [rowSumLinear_apply]

theorem adjugate_mean (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    mean M n = rowSum (R M n) := by
  rcases size_cases n hn with rfl | hn'
  · simp [mean,rowSum,average,allTrees,total,Tree.height,Tree.weight]
  · rw [mean_as_tail_sum M n hn,adjugate_one_series M n hn']
    rw [← rowSumLinear_apply, map_sum]
    apply Finset.sum_congr rfl
    intro h _
    simpa [rowSumLinear_apply] using partition_tail M n h hn'

private theorem weighted_adjugate (M : Model) (n : ℕ) (hn : 2 ≤ n) :
    2 • (R M n)^2 - R M n =
      ∑ h ∈ Finset.range (n-1), (2*(h : ℚ)+1) • (Q M n)^h := by
  rw [squared_adjugate_geometric M n hn, adjugate_one_series M n hn,
    Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  ext i j
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply]
  simp only [nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,smul_eq_mul]
  ring

theorem adjugate_variance (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    variance M n = rowSum (2 • (R M n)^2 - R M n) - (rowSum (R M n))^2 := by
  rcases size_cases n hn with rfl | hn'
  · have hm : mean M 1 = 0 := by simp [mean,average,allTrees,total,Tree.height,Tree.weight]
    simp [variance,hm,rowSum,average,allTrees,total,Tree.height,Tree.weight]
  · rw [variance_as_tail_sum M n hn, adjugate_mean M n hn, weighted_adjugate M n hn']
    congr 1
    rw [← rowSumLinear_apply, map_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [partition_tail M n h hn', map_smul]
    simp [rowSumLinear_apply]

private theorem height_deriv (M : Model) (r : ℕ) (S : Finset Tree) :
    iteratedDeriv r (fun z : ℝ => ∑ t ∈ S, (t.weight M : ℝ) * z^t.height) 1 =
      ∑ t ∈ S, (t.weight M : ℝ) * (t.height.descFactorial r : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    simp only [Finset.sum_insert hu]
    have h0 : ContDiffAt ℝ r (fun z : ℝ => (u.weight M : ℝ) * z^u.height) 1 := by fun_prop
    have h1 : ContDiffAt ℝ r (fun z : ℝ => ∑ t ∈ S, (t.weight M : ℝ) * z^t.height) 1 := by
      fun_prop
    change iteratedDeriv r ((fun z : ℝ => (u.weight M : ℝ)*z^u.height) +
      (fun z : ℝ => ∑ t ∈ S, (t.weight M : ℝ)*z^t.height)) 1 = _
    rw [iteratedDeriv_add h0 h1, ih, iteratedDeriv_const_mul (u.weight M : ℝ) (by fun_prop)]
    simp [iteratedDeriv_pow]

theorem factorial_moments (M : Model) (n r : ℕ) (_hn : 1 ≤ n) :
    (average M n (fun t => (t.height.descFactorial r : ℚ)) : ℝ) =
      iteratedDeriv r (fun z : ℝ => ∑ t ∈ allTrees n,
        (t.weight M : ℝ) * z^t.height / (total M n : ℝ)) 1 := by
  simp_rw [← Finset.sum_div]
  rw [iteratedDeriv_div_const, height_deriv]
  simp [average]

end HeightMoments
