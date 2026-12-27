module
public import BrownianSearch.Bounds
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BrownianSearch
open Finset
open scoped Classical

theorem completePair (a b x y t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x-t)^2/a + (y-t)^2/b =
      (x-y)^2/(a+b) + ((b*x+a*y)/(a+b)-t)^2 / (a*b/(a+b)) := by
  have hp : 0 < a+b := by positivity
  field_simp
  ring

theorem mergeEnergy (a b x y t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : feasible a (x-t)) (v : feasible b (y-t)) :
    (x-y)^2/(a+b) ≤ (x-t)^2/a + (y-t)^2/b := by
  rcases ha.eq_or_lt with rfl | pa
  · have q := u rfl
    rw [sub_eq_zero.mp q]
    simp [show (t-y)^2 = (y-t)^2 by ring]
  rcases hb.eq_or_lt with rfl | pb
  · have q := v rfl
    rw [sub_eq_zero.mp q]
    simp
  rw [completePair a b x y t pa pb]
  exact le_add_of_nonneg_right (by positivity)

theorem pathEnergy {E J : Type*} (s : Finset E) (j : Finset J) (a : E → ℝ)
    (z : J → E → ℝ) :
    (∑ k ∈ j, (∑ i ∈ s, a i * z k i)^2) ≤
      (∑ i ∈ s, (a i)^2) * ∑ k ∈ j, ∑ i ∈ s, (z k i)^2 := by
  rw [mul_sum]
  exact sum_le_sum fun k _ => sum_mul_sq_le_sq_mul_sq _ _ _

theorem separation {E J : Type*} (s : Finset E) (j : Finset J) (a : E → ℝ)
    (z : J → E → ℝ) (δ P : ℝ) (pp : 0 < P)
    (diff : δ ≤ ∑ k ∈ j, (∑ i ∈ s, a i * z k i)^2)
    (budget : (∑ k ∈ j, ∑ i ∈ s, (z k i)^2) ≤ P) :
    δ / P ≤ ∑ i ∈ s, (a i)^2 := by
  apply (div_le_iff₀ pp).mpr
  exact (diff.trans (pathEnergy _ _ _ _)).trans
    (mul_le_mul_of_nonneg_left budget (by positivity))

theorem box {S : State} (h b U : ℝ) (sep : Separated h S) (hp : 0 < h)
    (bp : 0 < b) (cap : b * S.piv.prod ≤ U) (e : ℝ) (he : e ∈ S.edges) :
    e ≤ ((h / S.tips) * U) / (b * (h / S.tips) ^ S.piv.length) := by
  have pt : 0 < S.tips := by linarith [(prune sep hp).1]
  apply (le_div_iff₀ (by positivity : 0 < b * (h / S.tips) ^ S.piv.length)).mpr
  nlinarith [mul_le_mul_of_nonneg_left (edgeBound sep hp e he) bp.le,
    mul_le_mul_of_nonneg_left cap (show 0 ≤ h / S.tips by positivity)]

theorem attained {X : Type*} [TopologicalSpace X] (A K : Set X) (D : X → ℝ)
    (b : X) (hb : b ∈ A) (compact : IsCompact K) (sub : K ⊆ A)
    (cover : ∀ x ∈ A, D x ≤ D b → x ∈ K) (cont : ContinuousOn D K) :
    ∃ x ∈ A, ∀ y ∈ A, D x ≤ D y := by
  have h := cover b hb le_rfl
  obtain ⟨x, hx, best⟩ := compact.exists_isMinOn ⟨b, h⟩ cont
  refine ⟨x, sub hx, fun y hy => ?_⟩
  rcases le_total (D y) (D b) with lo | hi
  · exact best (cover y hy lo)
  · exact (best h).trans hi

end BrownianSearch
