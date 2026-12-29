module
public import HitSpectrum.Defs
@[expose] public noncomputable section
namespace HitSpectrum
open Finset Real Filter Topology
open scoped Classical Matrix

variable {S : Type} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ)
  (exit fee root : S → ℝ) (rank : S → ℕ)
  (down : ∀ i j, Q i j ≠ 0 → rank j < rank i)
  (pos : ∀ i, 0 < exit i + fee i)

theorem equation (f : S → ℝ) :
    operator Q exit fee *ᵥ f = root ↔
      ∀ i, (exit i + fee i)*f i = root i + ∑ j, Q i j * f j := by
  rw [operator, Matrix.sub_mulVec, funext_iff]
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal,sub_eq_iff_eq_add]
  rfl

include down pos in
theorem unwind (f : S → ℝ) (law : operator Q exit fee *ᵥ f = root)
    (k : ℕ) (i : S) (hi : rank i < k) :
    f i = descend Q exit fee root k i := by
  induction k generalizing i with
  | zero => omega
  | succ n ih =>
    rw [descend, eq_div_iff (pos i).ne',mul_comm, (equation Q exit fee root f).mp law i]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases e : Q i j = 0
    · simp [e]
    rw [ih j (by have := down i j e; omega)]

include down pos in
theorem invertible : IsUnit (operator Q exit fee) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  funext i
  rw [unwind Q exit fee _ rank down pos f h (rank i+1) i (by omega)]
  exact (unwind Q exit fee _ rank down pos g rfl (rank i+1) i (by omega)).symm

include down pos in
theorem resolver (k : ℕ) (i : S) (hi : rank i < k) :
    ((operator Q exit fee)⁻¹ *ᵥ root) i = descend Q exit fee root k i := by
  have m := (Matrix.isUnit_iff_isUnit_det _).mp (invertible Q exit fee rank down pos)
  apply unwind Q exit fee root rank down pos _ _ k i hi
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ m,Matrix.one_mulVec]

omit [Fintype S] [DecidableEq S] in
theorem admissible {I : Type} [Fintype I] (a : S → I → ℝ) (z : I → ℝ) (r : ℝ)
    (rate : 0 ≤ r) (hz : ∀ i, z i ≤ 1) (ha : ∀ s i, 0 ≤ a s i)
    (ex : ∀ i, 0 < exit i) (i : S) :
    0 < exit i + penalty a z r i := by
  exact add_pos_of_pos_of_nonneg (ex i) (mul_nonneg rate
    (sum_nonneg fun j _ => mul_nonneg (ha i j) (sub_nonneg.mpr (hz j))))

end HitSpectrum
