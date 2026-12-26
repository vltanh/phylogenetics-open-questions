module
public import ResetClock.Range
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem certify {H R M : Vec} {k B a b d e : ℝ}
    (hk : 0 < k) (hk' : k < 1) (hH : Prob H) (hR : Prob R) (hM : Prob M)
    (x y : Vec) (u v w z : ℝ)
    (small : ∀ i, x i ≤ bounds k H R M i) (large : ∀ i, bounds k H R M i ≤ y i)
    (hx : ∀ i, 0 ≤ x i) (hu : x 0 ≤ u)
    (wide : ∀ i : Base, i ≠ 0 → total (upperVec x v) ≤ x 0 + 3*x i)
    (rest : total x - x 0 ≤ total (lowerVec (x 0) u)) (hv : v ≤ x 0)
    (l : B ≤ assocMass (lowerVec (x 0) u)) (h : assocMass (upperVec x v) ≤ B)
    (hy : 0 ≤ y 0) (hw : y 0 ≤ w) (least : ∀ i, y 0 ≤ y i) (other : y 0 < total y)
    (L : assocMass (lowerVec (y 0) w) ≤ B) (U : B ≤ assocMass (upperVec y z))
    (ha : a ≤ total (lowerVec (y 0) w)) (hb : total (lowerVec (x 0) u) ≤ b)
    (hd : d ≤ total (upperVec x v)) (he : total (upperVec y z) ≤ e) :
    encloses k B H R M a b d e := by
  intro r pos hr
  have eq : witness k B r H R M ↔ _ :=
    eliminate hk (show k*r < 1 by nlinarith) pos hr hH hR hM
  constructor
  · intro e
    obtain ⟨j,hj,mass,val⟩ := eq.mp e
    have inc (i) := (hj i).2.trans (large i)
    rw [← mass]
    exact ⟨ha.trans (smallest (pos.le.trans mass.ge) hy hw (inc 0)
      (L.trans val.ge)),(largest inc least other (val.le.trans U)).trans he⟩
  · rintro ⟨left,right⟩
    obtain ⟨j,hj,mass,val⟩ := between hx hu wide rest hv l h r (hb.trans left) (right.trans hd)
    exact eq.mpr ⟨j,fun i => ⟨(hj i).1,(hj i).2.trans (small i)⟩,mass,val⟩

theorem inside {k s : ℝ} {H R M x : Vec} (pos : 0 < k) (bound : k ≤ s)
    (hx : ∀ i, 0 ≤ x i ∧ x i * s ≤ H i ∧ x i ≤ R i ∧ x i ≤ M i) :
    ∀ i, x i ≤ bounds k H R M i := by
  intro i
  obtain ⟨a,b,c,d⟩ := hx i
  exact le_min ((le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left bound a).trans b)) (le_min c d)

theorem outside {k s : ℝ} {H R M x : Vec} (pos : 0 < k) (bound : s ≤ k)
    (hx : ∀ i, 0 ≤ x i ∧ (H i ≤ x i * s ∨ R i ≤ x i ∨ M i ≤ x i)) :
    ∀ i, bounds k H R M i ≤ x i := by
  intro i
  obtain ⟨a,b | c | d⟩ := hx i
  · exact le_trans (min_le_left _ _) ((div_le_iff₀ pos).mpr
      (b.trans (mul_le_mul_of_nonneg_left bound a)))
  · exact le_trans (min_le_right _ _) ((min_le_left _ _).trans c)
  · exact le_trans (min_le_right _ _) ((min_le_right _ _).trans d)

end ResetClock
