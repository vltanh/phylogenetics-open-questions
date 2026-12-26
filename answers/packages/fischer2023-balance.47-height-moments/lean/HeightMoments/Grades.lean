module

public import HeightMoments.Defs
import all HeightMoments.Defs

public noncomputable section
namespace HeightMoments
open scoped BigOperators
open MvPolynomial

def partCount {n : ℕ} (v : State n) : ℕ := ∑ i, (v.val i).val

theorem partCount_pos {n : ℕ} (v : State n) : 0 < partCount v := by
  obtain ⟨j,_,hj⟩ := v.2.2
  exact lt_of_lt_of_le hj (Finset.single_le_sum (f := fun i : Fin n => (v.val i).val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

theorem partCount_lt {n : ℕ} (v : State n) : partCount v < n := by
  obtain ⟨j,hj,hvj⟩ := v.2.2
  have hi : 0 < ∑ i : Fin n, i.val * (v.val i).val :=
    lt_of_lt_of_le (Nat.mul_pos hj hvj)
      (Finset.single_le_sum (f := fun i : Fin n => i.val * (v.val i).val)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  have ht := v.2.1
  simp_rw [Nat.add_mul, one_mul, Finset.sum_add_distrib] at ht
  unfold partCount
  omega

private theorem factor_homogeneous (M : Model) (s : ℕ) :
    (factor M s).IsHomogeneous (if s=1 then 1 else 2) := by
  by_cases h : s=1
  · simp only [factor,h,ite_true]
    exact isHomogeneous_X _ _
  · simp only [factor,ite_eq_right h]
    apply IsHomogeneous.sum
    intro i _
    exact ((isHomogeneous_X _ _).C_mul _).mul (isHomogeneous_X _ _)

private theorem exponent_degree {n : ℕ} (v : State n) : (exponents v).degree = partCount v := by
  simp [exponents, partCount, map_sum, Finsupp.degree_single]

theorem q_zero_unless_increasing (M : Model) {n : ℕ} (v w : State n)
    (h : partCount w ≤ partCount v) : Q M n v w = 0 := by
  let d : Fin n → ℕ := fun i => if i.val+1=1 then 1 else 2
  let e : Fin n → ℕ := fun i => d i * (v.val i).val
  have hp : (∏ i : Fin n, (factor M (i.val+1))^(v.val i).val).IsHomogeneous (∑ i, e i) :=
    IsHomogeneous.prod _ _ e (fun i _ => (factor_homogeneous M (i.val+1)).pow _)
  apply hp.coeff_eq_zero
  rw [exponent_degree]
  apply ne_of_lt
  refine lt_of_le_of_lt h ?_
  unfold partCount
  apply Finset.sum_lt_sum
  · intro i _
    change _ ≤ (if i.val+1=1 then 1 else 2) * (v.val i).val
    split <;> omega
  · obtain ⟨j,hj,hvj⟩ := v.2.2
    have hj' : j.val ≠ 0 := Nat.ne_of_gt hj
    exact ⟨j,Finset.mem_univ _,by simp [e,d,hj']; omega⟩

theorem q_power_zero (M : Model) {n : ℕ} (r : ℕ) (v w : State n)
    (h : partCount w < partCount v+r) : (Q M n ^ r) v w = 0 := by
  classical
  induction r generalizing w with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    have hvw : v≠w := by intro he; subst w; omega
    simp [hvw]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : partCount u < partCount v+r
    · rw [ih u hu, zero_mul]
    · rw [q_zero_unless_increasing M u w (by omega), mul_zero]

theorem nilpotence (M : Model) (n : ℕ) (hn : 2 ≤ n) : (Q M n)^(n-1) = 0 := by
  ext v w
  apply q_power_zero
  have h0 := partCount_pos v
  have h1 := partCount_lt w
  omega

end HeightMoments
