module
public import RateHull.Shift
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RateHull
open Finset
open scoped Classical

theorem disguise {n : ℕ} {T X K : Type} [Finite T] [AddCommGroup X] [Module ℝ X]
    (F : T → ℝ → X →ₗ[ℝ] (Fin n → ℝ)) (mom : X →ₗ[ℝ] (K → ℝ))
    (p : X) (h : Fin n → X) (accept : X → Prop) (y : Fin n → ℝ)
    (base : ∀ i, F i 0 p = y) (vanish : ∀ j, mom (h j) = 0)
    (cp : ∀ i, ContinuousAt (fun t => F i t p) 0)
    (ch : ∀ i j, ContinuousAt (fun t => F i t (h j)) 0)
    (a u : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (sep : Function.Injective u)
    (non : ∀ k, a k ≠ 0)
    (law : ∀ i k j, F i 0 (h j) k = a k * Real.exp (-(u k)*s*j.val))
    {ε : ℝ} (bound : 0 < ε)
    (safe : ∀ x : Fin n → ℝ, ‖x‖ < ε → accept (p + ∑ j, x j • h j)) :
    ∃ t, 0 < t ∧ t < ε ∧ ∀ i, ∃ q, accept q ∧ mom q = mom p ∧ F i t q = y := by
  let A := fun i t => Matrix.of (fun k j => F i t (h j) k)
  let b := fun i t => y - F i t p
  have ca : ∀ i, ContinuousAt (A i) 0 := by
    intro i
    exact continuousAt_pi.mpr fun k => continuousAt_pi.mpr fun j =>
      (continuous_apply k).continuousAt.comp (ch i j)
  have cb : ∀ i, ContinuousAt (b i) 0 :=
    fun i => continuousAt_const.sub (cp i)
  have det : ∀ i, (A i 0).det ≠ 0 :=
    fun i => translated a u s hs sep non _ (law i)
  obtain ⟨t,pos,lt,sol⟩ := common A b ca cb det (by simp [b,base]) bound
  refine ⟨t,pos,lt,fun i => ?_⟩
  obtain ⟨x,sm,eq⟩ := sol i
  refine ⟨_,safe x sm,by simp [map_sum,vanish],?_⟩
  have e : ∑ j, x j • F i t (h j) = y - F i t p := by
    rw [show y - F i t p = (A i t).mulVec x from eq.symm]
    ext k
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct,A,mul_comm]
  rw [map_add,map_sum]
  simp only [map_smul,e,add_sub_cancel]

theorem ambiguity {X Y Z : Type} (obs : X → Y) (target : X → Z) (x x' : X)
    (eq : obs x = obs x') (diff : target x ≠ target x') :
    ¬ ∃ estimate : Y → Z, ∀ a, estimate (obs a) = target a := by
  rintro ⟨f,h⟩
  exact diff ((h x).symm.trans ((congrArg f eq).trans (h x')))

theorem exampleValues (v : ℕ → ℝ)
    (defn : ∀ t, v t = ((19/20 : ℝ)^t + (1/2 : ℝ)^t)/2) :
    v 12 ^ 2 < v 11 ^ 2 ∧ v 11 ^ 2 < v 21 * v 3 := by
  norm_num [defn]

end RateHull
