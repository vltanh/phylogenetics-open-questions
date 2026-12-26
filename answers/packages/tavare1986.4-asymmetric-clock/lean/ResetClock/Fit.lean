module
public import ResetClock.Kernel
import Mathlib.Tactic
@[expose] public noncomputable section
namespace ResetClock
open Finset
open scoped Classical

theorem inverse {a : ℝ} {p m : Vec} (ha : a < 1) (hp : Prob p) (hm : Prob m)
    (h : ∀ i, a*p i ≤ m i) :
    Prob (noise a p m) ∧ mix a p (noise a p m) = m := by
  have pos := sub_pos.mpr ha
  constructor
  · refine ⟨fun i => div_nonneg (sub_nonneg.mpr (h i)) pos.le, ?_⟩
    simp only [noise, ← sum_div, sum_sub_distrib, hm.2, ← mul_sum, hp.2, mul_one]
    exact div_self pos.ne'
  · funext i
    unfold mix noise
    rw [mul_div_cancel₀ _ pos.ne']
    ring

theorem necessary {a : ℝ} (p : Vec) {q : Vec} (ha : a ≤ 1) (hq : Prob q) (i : Base) :
    a*p i ≤ mix a p q i := le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr ha) (hq.1 i))

theorem feasible {k r : ℝ} {p H R M : Vec} (hk : 0 < k) (hh : k*r < 1)
    (hr : r < 1) (hp : Prob p) (hH : Prob H) (hR : Prob R) (hM : Prob M) :
    Fits (k*r) r p H R M ↔ ∀ i, r*p i ≤ bounds k H R M i := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,rfl,rfl,rfl⟩ i
    exact le_min ((le_div_iff₀ hk).mpr (by
      rw [show r*p i*k = k*r*p i by ring]
      exact necessary p hh.le hx i))
      (le_min (necessary p hr.le hy i) (necessary p hr.le hz i))
  · intro f
    have t (i) := le_min_iff.mp (f i)
    obtain ⟨x,hx⟩ := inverse hh hp hH (fun i => by
      rw [show k*r*p i = r*p i*k by ring]
      exact (le_div_iff₀ hk).mp (t i).1)
    obtain ⟨y,hy⟩ := inverse hr hp hR (fun i => (le_min_iff.mp (t i).2).1)
    obtain ⟨z,hz⟩ := inverse hr hp hM (fun i => (le_min_iff.mp (t i).2).2)
    exact ⟨_,_,_,x,y,z,hx,hy,hz⟩

theorem scaled (r : ℝ) {p : Vec} (hp : Prob p) :
    total (fun i => r*p i) = r ∧
    assocMass (fun i => r*p i) = r^2 * (1-dot p p) := by
  have h : total (fun i => r*p i) = r := by simp [total, ← mul_sum, hp.2]
  refine ⟨h,?_⟩
  rw [assocMass,h]
  have e (i) : r*p i*(r*p i) = r^2*(p i*p i) := by ring
  simp only [dot, e, ← mul_sum]
  ring

theorem eliminate {k r B : ℝ} {H R M : Vec} (hk : 0 < k) (hh : k*r < 1)
    (pos : 0 < r) (hr : r < 1) (hH : Prob H) (hR : Prob R) (hM : Prob M) :
    (∃ p, Prob p ∧ Fits (k*r) r p H R M ∧ r^2 * (1-dot p p) = B) ↔
    (∃ u : Vec, (∀ i, 0 ≤ u i ∧ u i ≤ bounds k H R M i) ∧
      total u = r ∧ assocMass u = B) := by
  constructor
  · rintro ⟨p,hp,f,e⟩
    exact ⟨fun i => r*p i,fun i => ⟨mul_nonneg pos.le (hp.1 i),
      (feasible hk hh hr hp hH hR hM).mp f i⟩,(scaled r hp).1,(scaled r hp).2.trans e⟩
  · rintro ⟨u,hu,sum,mass⟩
    let p : Vec := fun i => u i / r
    have hp : Prob p := by
      refine ⟨fun i => div_nonneg (hu i).1 pos.le, ?_⟩
      dsimp [p]
      rw [← sum_div, show ∑ i, u i = r from sum, div_self pos.ne']
    have eq : (fun i => r*p i) = u := funext fun i => mul_div_cancel₀ _ pos.ne'
    refine ⟨p,hp,(feasible hk hh hr hp hH hR hM).mpr ?_,?_⟩
    · intro i
      exact (congrFun eq i).le.trans (hu i).2
    · rw [← (scaled r hp).2,eq,mass]

theorem time_order {T k a b : ℝ} (hT : 0 < T) (hk : 0 < k) (hk' : k < 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) : age T k b < age T k a := by
  have hb' := ha.trans hab
  have neg (x : ℝ) (h : 0 < x) (u : x < 1) : Real.log (k*x) < 0 :=
    Real.log_neg (mul_pos hk h) (by nlinarith)
  apply mul_lt_mul_of_pos_left _ hT
  rw [← neg_div_neg_eq (Real.log b), ← neg_div_neg_eq (Real.log a),
    div_lt_div_iff₀ (neg_pos.mpr (neg _ hb' hb)) (neg_pos.mpr (neg _ ha (hab.trans hb))),
    Real.log_mul hk.ne' ha.ne', Real.log_mul hk.ne' hb'.ne']
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr (Real.log_lt_log ha hab))
    (Real.log_neg hk hk')]

end ResetClock
