module
public import ResetClock.Data
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem human_pair {p : Vec} (k r : ℝ) (x y : Vec) (hp : Prob p) :
    (∑ i, joint p (rowK (k*r) x) (fun j => mix r (rowK k p j) y) i i) -
      dot (mix (k*r) p x) (mix r p y) = (k*r)^2 * (1-dot p p) := by
  have eq (a b : Base) : mix r (rowK k p a) y b =
      k*r * ((if a = b then 1 else 0) - p b) + mix r p y b := by
    unfold mix rowK
    unfold mix
    ring
  have id (i : Base) :
      joint p (rowK (k*r) x) (fun j => mix r (rowK k p j) y) i i =
        joint p (rowK (k*r) x) (rowK (k*r) p) i i +
          mix (k*r) p x i * (mix r p y i - p i) := by
    have w (j : Base) : mix r (rowK k p j) y i =
        rowK (k*r) p j i + (mix r p y i - p i) := by
      rw [eq]
      unfold rowK mix
      ring
    unfold joint
    simp only [w, mul_add, sum_add_distrib]
    rw [← sum_mul, propagate _ _ hp]
  have diag : mix (k*r) p p = p := by ext; unfold mix; ring
  simp_rw [id]
  rw [sum_add_distrib]
  have q := trace (k*r) (k*r) x p hp
  rw [diag] at q
  simp only [dot, mul_sub, sum_sub_distrib] at q ⊢
  linarith

theorem ratio {k r D A B : ℝ} (ha : (k*r)^2*D = A) (hb : r^2*D = B) :
    k^2*B = A := by rw [← ha,← hb]; ring

theorem stationarity {p : Vec} (a : ℝ) (i : Base) : mix a p p i = p i := by
  unfold mix
  ring

theorem asymmetry (P : Base → Vec) (i : Base)
    (different : (∑ j, P i j) ≠ ∑ j, P j i) : ∃ j, P i j ≠ P j i := by
  by_contra! h
  exact different (sum_congr rfl fun j _ => h j)

theorem badPool {r : ℝ} (hr : 0.850106 ≤ r) (limit : r < 1)
    (h : ℝ) : ¬ Fits h r (average albH albR albM) albH albR albM := by
  rintro ⟨_,q,_,_,hq,_,_,eq,_⟩
  have e := necessary (average albH albR albM) limit.le hq 3
  rw [eq] at e
  norm_num [average,albH,albR,albM] at e
  linarith

end ResetClock
