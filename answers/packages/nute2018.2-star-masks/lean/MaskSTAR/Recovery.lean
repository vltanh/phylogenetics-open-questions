module
public import MaskSTAR.Attain
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MaskSTAR
open Finset
open scoped Classical

variable {α : Type}

theorem clade (U C : Finset α) (sub : C ⊆ U) (T : α → ℝ)
    (inside : ∀ k ∈ C, T k < 1/3)
    (outside : ∀ k ∈ U, k ∉ C → 1/3 < T k) :
    2 + (U.filter (fun k => T k < 1/3)).card = 2 + C.card := by
  have eq : U.filter (fun k => T k < 1/3) = C := by
    ext k
    rw [mem_filter]
    exact ⟨fun h => by_contra fun b => (outside k h.1 b).not_ge h.2.le,
      fun h => ⟨sub h, inside k h⟩⟩
  rw [eq]

theorem sideGap (x y z a u e : ℝ) (lt : 6*e < y-x)
    (ha : |a+(z+y/3)| ≤ e) (hu : |u+(z+x/3)| ≤ e) : a < u := by
  rw [abs_le] at ha hu
  linarith

theorem unrootedGap (x y a o u v e : ℝ) (lt : 12*e < y-x) (pos : 0 ≤ x)
    (ha : |a+(x+y/3)| ≤ e) (hu : |u+(x+x/3)| ≤ e)
    (ho : |o| ≤ e) (hv : |v| ≤ e) :
    0 < pairGap a o u v ∧ a < u ∧ a < o := by
  have h := (abs_nonneg _).trans hv
  rw [abs_le] at ha hu ho hv
  unfold pairGap
  constructor
  · linarith
  constructor <;> linarith

theorem mergeGap (a o u v r s d : ℝ)
    (h : 0 < pairGap a o u v) (k : 0 < pairGap a o r s) :
    0 < pairGap a o ((u+r-d)/2) ((v+s-d)/2) := by
  unfold pairGap at *
  linarith

theorem weighted (a u v t : ℝ) (l : a < u) (r : a < v) (lo : 0 ≤ t) (hi : t ≤ 1) :
    a < t*u+(1-t)*v := by
  rcases eq_or_lt_of_le lo with e|e
  · simpa [← e]
  linarith [mul_lt_mul_of_pos_left l e, mul_le_mul_of_nonneg_left r.le (sub_nonneg.mpr hi)]

theorem threshold (t : ℝ) (pos : 0 < t) :
    Real.exp (-t)/3 < 1/3 ∧ 1/3 < 1-2*Real.exp (-t)/3 := by
  have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pos)
  constructor <;> linarith

end MaskSTAR
