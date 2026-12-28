module

public import LogDetBound.ClockDefs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section
namespace LogDetBound

noncomputable section

open Matrix NormedSpace
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.Operator in
theorem exp_series (M : Mat ι) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n) (exp M) := by
  rw [exp_eq_tsum ℝ]
  exact (expSeries_summable' (𝕂 := ℝ) M).hasSum

theorem exp_null_vector (M : Mat ι) (x : ι → ℝ) (hx : M *ᵥ x = 0) :
    exp M *ᵥ x = x := by
  let L : Mat ι →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun N => N *ᵥ x
      map_add' := fun _ _ => add_mulVec _ _ _
      map_smul' := fun _ _ => smul_mulVec _ _ _ }
  have h := (exp_series M).map L L.continuous_of_finiteDimensional
  have he : (L ∘ (fun n : ℕ => (n.factorial : ℝ)⁻¹ • M ^ n)) =
      fun n => if n = 0 then x else 0 := by
    funext n
    cases n with
    | zero => simp [L]
    | succ n =>
      change (((n+1).factorial : ℝ)⁻¹ • M ^ (n+1)) *ᵥ x = _
      simp [smul_mulVec, pow_succ, ← mulVec_mulVec, hx]
  rw [he] at h
  exact h.unique (hasSum_ite_eq 0 x)

theorem powers_nonneg (M : Mat ι) (h : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : ι) :
    0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (h k j)

theorem exp_entry_pos (M : Mat ι) (h : ∀ i j, 0 < M i j) (i j : ι) :
    0 < exp M i j := by
  let L := Matrix.entryLinearMap ℝ ℝ i j (m := ι) (n := ι)
  have hs := (exp_series M).map L L.continuous_of_finiteDimensional
  change 0 < L (exp M)
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_pos ?_ 1 ?_
  · intro n
    change 0 ≤ ((n.factorial : ℝ)⁻¹ • M ^ n) i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (powers_nonneg M (fun i j => (h i j).le) n i j)
  · simpa [L] using h i j

open scoped Matrix.Norms.Operator in
theorem exp_shift (M : Mat ι) (s : ℝ) :
    exp (M + s • (1 : Mat ι)) = Real.exp s • exp M := by
  have h : exp (s • (1 : Mat ι)) = Real.exp s • (1 : Mat ι) := by
    rw [Real.exp_eq_exp_ℝ, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    exact (algebraMap_exp_comm (𝔸 := Mat ι) s).symm
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right M).smul_right s), h,
    mul_smul_comm, mul_one]

theorem transition_positive (R : Rate ι) (t : ℝ) (ht : 0 < t) (i j : ι) :
    0 < transition R t i j := by
  let M := t • R.Q
  let s := 1 + ∑ k, |M k k|
  have h (a b : ι) : 0 < (M + s • (1 : Mat ι)) a b := by
    by_cases hab : a = b
    · subst b
      have hle : |M a a| ≤ ∑ k, |M k k| :=
        Finset.single_le_sum (fun k _ => abs_nonneg (M k k)) (Finset.mem_univ a)
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, s]
      linarith [neg_le_abs (M a a)]
    · simpa [M, Matrix.one_apply, hab] using mul_pos ht (R.off a b hab)
  have hp := exp_entry_pos _ h i j
  rw [exp_shift, Matrix.smul_apply, smul_eq_mul] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos s).le

theorem transition_zero (R : Rate ι) : transition R 0 = 1 := by
  simp [transition]

theorem transition_kernel (R : Rate ι) (t : ℝ) (ht : 0 ≤ t) :
    StationaryKernel R.π (transition R t) := by
  constructor
  · intro i j
    rcases ht.eq_or_lt with h|h
    · rw [← h, transition_zero, Matrix.one_apply]
      split <;> norm_num
    · exact (transition_positive R t h i j).le
  · intro i
    have h := exp_null_vector (t • R.Q) (fun _ => 1)
      (by rw [smul_mulVec, R.rows, smul_zero])
    simpa [transition, Matrix.mulVec, dotProduct] using congrFun h i
  · intro j
    have h := exp_null_vector (t • R.Q)ᵀ R.π
      (by rw [mulVec_transpose, vecMul_smul, R.stationary, smul_zero])
    rw [Matrix.exp_transpose, mulVec_transpose] at h
    exact congrFun h j

theorem transition_compose (R : Rate ι) (s t : ℝ) :
    transition R (s + t) = transition R s * transition R t := by
  unfold transition
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl R.Q).smul_left s).smul_right t)

theorem transition_unit (R : Rate ι) (t : ℝ) : IsUnit (transition R t) :=
  Matrix.isUnit_exp _

end

end LogDetBound
