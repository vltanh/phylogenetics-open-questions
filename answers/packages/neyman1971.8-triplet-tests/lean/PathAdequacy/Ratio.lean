module
public import PathAdequacy.Switch
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {a b : ℕ → ℝ} {L U : ℕ}

theorem all_pairs (hb : ∀ k ∈ Icc L U, 0 < b k) (adj : boundedRatio a b L U)
    (i j : ℕ) (hi : L ≤ i) (hj : j ≤ U) (le : i ≤ j) :
    a j * b i ≤ a i * b j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ k ik ih =>
    have h := adj k (hi.trans ik) hj
    have p := hb k (mem_Icc.mpr ⟨hi.trans ik,by omega⟩)
    have pi := hb i (mem_Icc.mpr ⟨hi,by omega⟩)
    have pn := hb (k+1) (mem_Icc.mpr ⟨by omega,hj⟩)
    apply le_of_mul_le_mul_right _ p
    linarith only [mul_le_mul_of_nonneg_right h pi.le,
      mul_le_mul_of_nonneg_right (ih (by omega)) pn.le]

theorem compare_rows (hb : ∀ k ∈ Icc L U, 0 < b k) (adj : boundedRatio a b L U)
    (g : ℕ → ℝ) (mono : Monotone g) :
    (∑ k ∈ Icc L U, a k * g k) * (∑ k ∈ Icc L U, b k) ≤
    (∑ k ∈ Icc L U, a k) * ∑ k ∈ Icc L U, b k * g k := by
  let S := Icc L U
  let h := fun i j => a i * g i * b j - a i * (b j * g j)
  have pair (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : h i j + h j i ≤ 0 := by
    have localStep (i j : ℕ) (lo : i ∈ S) (up : j ∈ S) (le : i ≤ j) :
        h i j + h j i ≤ 0 := by
      have cmp := all_pairs hb adj i j (mem_Icc.mp lo).1 (mem_Icc.mp up).2 le
      dsimp [h]
      linarith only [mul_nonneg (sub_nonneg.mpr cmp) (sub_nonneg.mpr (mono le))]
    rcases le_total i j with e|e
    · exact localStep i j hi hj e
    rw [add_comm]
    exact localStep j i hj hi e
  have s : (∑ i ∈ S, ∑ j ∈ S, (h i j + h j i)) ≤ 0 :=
    sum_nonpos fun i hi => sum_nonpos fun j hj => pair i hi j hj
  simp only [sum_add_distrib] at s
  have eq : (∑ i ∈ S, ∑ j ∈ S, h j i) = ∑ i ∈ S, ∑ j ∈ S, h i j := sum_comm
  rw [eq] at s
  have nonpos : (∑ i ∈ S, ∑ j ∈ S, h i j) ≤ 0 := by linarith
  apply sub_nonpos.mp
  simpa only [h,S,sum_sub_distrib,← mul_sum,← sum_mul] using nonpos

theorem ratio_of_recurrence (A B : ℕ → ℝ)
    (pos : ∀ k, L ≤ k → k < U → 0 < A k)
    (le : ∀ k, L ≤ k → k < U → a (k+1) * A k ≤ a k * B k)
    (eq : ∀ k, L ≤ k → k < U → b (k+1) * A k = b k * B k)
    (hb : ∀ k ∈ Icc L U, 0 < b k) : boundedRatio a b L U := by
  intro k l u
  apply le_of_mul_le_mul_right _ (pos k l u)
  linarith only [mul_le_mul_of_nonneg_right (le k l u)
    (hb k (mem_Icc.mpr ⟨l,u.le⟩)).le,congrArg (a k * ·) (eq k l u)]

end PathAdequacy
