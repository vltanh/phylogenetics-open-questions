module
public import MixtureRisk.Order
public import MixtureRisk.Distance
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I : Type} [Fintype I]

theorem sorting (w R : I → ℝ) (hw : law w) (i j : I)
    (wi : 0 < w i) (wj : 0 < w j) (lt : R i < R j)
    (a b c d e : ℝ) (ab : a < b) (bc : b < c) (cd : c < d) :
    low (MixtureRisk.dist w R) a b c d e < mid (MixtureRisk.dist w R) a b c d e ∧
    mid (MixtureRisk.dist w R) a b c d e < high (MixtureRisk.dist w R) a b c d e := by
  constructor
  · have h := exchange w R hw i j wi wj lt (a+b+e) (c-b) (d-a)
      (sub_pos.mpr bc) (sub_pos.mpr (ab.trans (bc.trans cd)))
    rw [show a+b+e+(c-b)+(d-a) = c+d+e by ring,
      show a+b+e+(c-b) = a+c+e by ring,
      show a+b+e+(d-a) = b+d+e by ring] at h
    exact h
  · have h := exchange w R hw i j wi wj lt (a+c+e) (d-c) (b-a)
      (sub_pos.mpr cd) (sub_pos.mpr ab)
    rw [show a+c+e+(d-c)+(b-a) = b+d+e by ring,
      show a+c+e+(d-c) = a+d+e by ring,
      show a+c+e+(b-a) = b+c+e by ring] at h
    exact h

theorem thresholds (g : ℝ → ℝ) (mono : StrictMono g) (cont : Continuous g)
    (a b c d : ℝ) (ab : a < b) (bc : b < c) (cd : c < d)
    (base : low g a b c d 0 < mid g a b c d 0 ∧ mid g a b c d 0 < high g a b c d 0) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ low g a b c d u = mid g a b c d 0 ∧
      low g a b c d v = high g a b c d 0 ∧
      ∀ e, risk g a b c d e = if e < u then 2/3 else if e < v then 1/3 else 0 := by
  have inc : StrictMono (low g a b c d) := by
    intro x y hxy
    exact add_lt_add (mono (add_lt_add_right hxy _)) (mono (add_lt_add_right hxy _))
  have hc : Continuous (low g a b c d) := by
    unfold low
    fun_prop
  have top : high g a b c d 0 < low g a b c d (d-a+1) := by
    unfold high low
    exact add_lt_add (mono (by linarith)) (mono (by linarith))
  have iv := intermediate_value_Icc (show 0 ≤ d-a+1 by linarith) hc.continuousOn
  obtain ⟨u, _, hu⟩ := iv (show mid g a b c d 0 ∈ _ from
    ⟨base.1.le, (base.2.trans top).le⟩)
  obtain ⟨v, _, hv⟩ := iv (show high g a b c d 0 ∈ _ from
    ⟨(base.1.trans base.2).le, top.le⟩)
  have up : 0 < u := inc.lt_iff_lt.mp (by rw [hu]; exact base.1)
  have uv : u < v := inc.lt_iff_lt.mp (by rw [hu, hv]; exact base.2)
  refine ⟨u, v, up, uv, hu, hv, fun e => ?_⟩
  simp only [risk, ← hu, ← hv, inc.lt_iff_lt]
  by_cases h : e < u
  · norm_num [h, h.trans uv]
  · by_cases h' : e < v <;> simp [h, h']

end MixtureRisk
