module
public import GroupElimination.Principles
import Mathlib.Tactic

public noncomputable section
namespace GroupElimination

private theorem singleton_lt_one (R : Rule) (n : ℕ) : R.p 0 (n+1) < 1 := by
  have lim := Finset.single_le_sum (f:=fun j : Fin (n+2) =>
      ((n+2).choose j : ℝ) * R.p j (n+1-j))
      (fun j _ => mul_nonneg (by positivity) (R.nonneg _ _)) (Finset.mem_univ (Fin.last (n+1)))
  rw [R.normalized (n+1)] at lim
  simp only [Fin.val_last, Nat.sub_self, Nat.choose_succ_self_right] at lim
  rw [R.symm (n+1) 0] at lim
  push_cast at lim
  nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (R.nonneg 0 (n+1))]

private def multiplier (R : Rule) : ℕ → ℝ
  | 0 => 1
  | n+1 => multiplier R n / (1-R.p 0 (n+1))

private theorem multiplier_pos (R : Rule) (n : ℕ) : 0 < multiplier R n := by
  induction n with
  | zero => norm_num [multiplier]
  | succ n ih => exact div_pos ih (sub_pos.mpr (singleton_lt_one R n))

/-- The normalized and Pascal presentations agree for every sampling-consistent rule. -/
theorem normalized_representation (R : Rule) :
    ∃ W : Weights, ∀ i j, split W (i+1) (j+1) = R.p i j := by
  let W : Weights := {
    q := fun i j => multiplier R (i+j) * R.p i j
    unit := by simpa [multiplier] using R.normalized 0
    symm := fun i j => by rw [Nat.add_comm i j, R.symm i j]
    nonneg := fun i j => mul_nonneg (multiplier_pos R _).le (R.nonneg i j)
    pascal := fun i j => by
      rw [show i+1+j=i+j+1 by omega, show i+(j+1)=i+j+1 by omega, ← mul_add,
        R.sampling, multiplier]
      field_simp [(sub_pos.mpr (singleton_lt_one R (i+j))).ne'] }
  have scal (n : ℕ) : scale W n = multiplier R n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change scale W n + multiplier R (0+(n+1)) * R.p 0 (n+1) = multiplier R (n+1)
      rw [Nat.zero_add, ih, multiplier]
      field_simp [(sub_pos.mpr (singleton_lt_one R n)).ne']

      ring
  refine ⟨W, fun i j => ?_⟩
  simp only [split, weight, Nat.add_sub_cancel, show i+1+(j+1)-2=i+j by omega, scal]
  change multiplier R (i+j) * R.p i j / multiplier R (i+j) = R.p i j
  field_simp [(multiplier_pos R _).ne']

private theorem row_sum (W : Weights) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ((n+1).choose j : ℝ)*W.q j (n-j)) = scale W n := by
  induction n with
  | zero => simp [scale, W.unit]
  | succ n ih =>
    rw [pascal_weighted_sum_step n (fun j => W.q j (n+1-j)), Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
    rw [add_right_comm, ← Finset.sum_add_distrib, scale, ← ih, W.symm (n+1) 0]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have lt : j<n+1 := Finset.mem_range.mp hj
    rw [show n+1-j=n-j+1 by omega, show n+1-(j+1)=n-j by omega,
      ← mul_add, add_comm (W.q j _), ← W.pascal]

/-- Every nonnegative symmetric Pascal table gives a properly normalized
sampling-consistent kernel, including those built from a finite mixing measure. -/
theorem pascal_representation (W : Weights) :
    ∃ R : Rule, ∀ i j, R.p i j = split W (i+1) (j+1) := by
  have prob (i j : ℕ) : split W (i+1) (j+1) = W.q i j / scale W (i+j) := by
    simp [split, weight, show i+1+(j+1)-2=i+j by omega]
  refine ⟨{
    p := fun i j => W.q i j / scale W (i+j)
    symm := fun i j => by rw [W.symm i j, Nat.add_comm i j]
    nonneg := fun i j => div_nonneg (W.nonneg _ _) (scale_pos W _).le
    normalized := ?_
    sampling := ?_ }, fun i j => (prob i j).symm⟩
  · intro n
    simp only [show ∀ j : Fin (n+1), (j:ℕ)+(n-j)=n from fun j => by have := j.isLt; omega]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => ((n+1).choose j : ℝ)*W.q j (n-j)),
      row_sum, div_self (scale_pos W _).ne']
  · intro i j
    rw [show i+1+j=i+j+1 by omega, show i+(j+1)=i+j+1 by omega, Nat.zero_add,
      ← add_div, ← W.pascal]
    have hp := (scale_pos W (i+j+1)).ne'
    rw [scale] at hp ⊢
    field_simp [(scale_pos W (i+j)).ne', hp]

    ring

end GroupElimination
