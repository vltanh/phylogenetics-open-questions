module
public import ResetClock.Extrema
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem interpolate {c u v : Vec} {r B : ℝ}
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ c i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ c i)
    (tu : total u = r) (tv : total v = r) (lo : assocMass u ≤ B) (hi : B ≤ assocMass v) :
    ∃ w : Vec, (∀ i, 0 ≤ w i ∧ w i ≤ c i) ∧ total w = r ∧ assocMass w = B := by
  have hc : Continuous fun a : ℝ => assocMass (mix a v u) := by
    unfold assocMass total dot mix
    fun_prop
  have e0 : mix 0 v u = u := by ext i; simp [mix]
  have e1 : mix 1 v u = v := by ext i; simp [mix]
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show B ∈ Set.Icc (assocMass (mix 0 v u)) (assocMass (mix 1 v u)) by
      rw [e0,e1]; exact ⟨lo,hi⟩)
  refine ⟨mix a v u, fun i => ?_,?_,e⟩
  · refine ⟨add_nonneg (mul_nonneg ha.1 (hv i).1)
      (mul_nonneg (sub_nonneg.mpr ha.2) (hu i).1),?_⟩
    unfold mix
    nlinarith [mul_le_mul_of_nonneg_left (hu i).2 (sub_nonneg.mpr ha.2),
      mul_le_mul_of_nonneg_left (hv i).2 ha.1]
  · unfold total at *
    simp only [mix, sum_add_distrib, ← mul_sum,tv,tu]
    ring

theorem between {c : Vec} {t z B : ℝ}
    (hc : ∀ i, 0 ≤ c i) (ht : c 0 ≤ t)
    (wide : ∀ i : Base, i ≠ 0 → total (upperVec c z) ≤ c 0 + 3*c i)
    (base : total c - c 0 ≤ total (lowerVec (c 0) t))
    (hz : z ≤ c 0) (hL : assocMass (lowerVec (c 0) t) ≥ B)
    (hU : assocMass (upperVec c z) ≤ B) (r : ℝ)
    (left : total (lowerVec (c 0) t) ≤ r) (right : r ≤ total (upperVec c z)) :
    ∃ w : Vec, (∀ i, 0 ≤ w i ∧ w i ≤ c i) ∧ total w = r ∧ assocMass w = B := by
  let a := (r-c 0)/3
  let b := r-(total c-c 0)
  have lo : total (lowerVec (c 0) t) = c 0 + 3*t := by
    rw [total4]; simp [lowerVec]; ring
  have hi : total (upperVec c z) = total c-c 0+z := by
    rw [total4,total4]; simp [upperVec]; ring
  have hp : 0 ≤ b := sub_nonneg.mpr (base.trans left)
  have hq : b ≤ z := by unfold b; linarith
  have ha : t ≤ a := by unfold a; linarith
  apply interpolate (u := upperVec c b) (v := lowerVec (c 0) a)
  · intro i
    fin_cases i <;> simp [upperVec,hp,hq.trans hz,hc]
  · intro i
    by_cases h : i = 0
    · subst i; simp [lowerVec,hc]
    have hh : a ≤ c i := by unfold a; linarith [wide i h]
    have e : lowerVec (c 0) a i = a := by fin_cases i <;> simp_all [lowerVec]
    rw [e]
    exact ⟨(hc 0).trans (ht.trans ha),hh⟩
  · unfold b
    rw [total4,total4]
    simp [upperVec]
    ring
  · unfold a
    rw [total4]
    simp [lowerVec]
    ring
  · apply le_trans _ hU
    unfold assocMass
    rw [dot4,dot4,total4,total4]
    simp [upperVec]
    linarith [mul_nonneg (sub_nonneg.mpr hq) (hc 1),mul_nonneg (sub_nonneg.mpr hq) (hc 2),
      mul_nonneg (sub_nonneg.mpr hq) (hc 3)]
  · apply le_trans hL
    unfold assocMass
    rw [dot4,dot4,total4,total4]
    simp [lowerVec]
    nlinarith [hc 0]

end ResetClock
