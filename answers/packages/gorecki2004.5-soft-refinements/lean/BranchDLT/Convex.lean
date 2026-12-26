module
public import BranchDLT.Orient
import Mathlib.Tactic
@[expose] public noncomputable section
namespace BranchDLT
open Finset
open scoped Classical

variable {I P : Type*}

variable [Fintype I]

theorem balance (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ) (stay : P)
    (l m r : ℤ) (mid : l+r = 2*m) (f g : I → P)
    (hf : works ok stay l f) (hg : works ok stay r g) :
    ∃ u v, works ok stay m u ∧ works ok stay m v ∧
      total w a b m u + total w a b m v = total w a b l f + total w a b r g := by
  let d (i : I) (p : P) := unitAt (f i) p - unitAt (g i) p
  obtain ⟨c,hc,h⟩ := orient univ d fun i _ => ⟨f i, g i, fun _ => rfl⟩
  let u (i : I) := if c i = 1 then f i else g i
  let v (i : I) := if c i = 1 then g i else f i
  have cap (p) (hp : p ≠ stay) : load u p ≤ m ∧ load v p ≤ m := by
    have e : load u p - load v p = ∑ i, c i*d i p := by
      unfold load
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases hc i with hi|hi <;> simp [u,v,d,hi]
    have eq : load u p + load v p = load f p + load g p := by
      unfold load
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold u v
      split <;> ring
    have z := h p
    have A := hf.2 p hp
    have B := hg.2 p hp
    omega
  refine ⟨u,v,⟨?_,fun p hp => (cap p hp).1⟩,⟨?_,fun p hp => (cap p hp).2⟩,?_⟩
  · intro i
    unfold u
    split <;> first | exact hf.1 i | exact hg.1 i
  · intro i
    unfold v
    split <;> first | exact hf.1 i | exact hg.1 i
  · have e : (∑ i, w i (u i)) + ∑ i, w i (v i) = (∑ i, w i (f i)) + ∑ i, w i (g i) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold u v
      split <;> ring
    unfold total
    linear_combination e - a * mid

theorem convex (ok : I → P → Prop) (w : I → P → ℤ) (a b : ℤ) (stay : P)
    (l m r x y z : ℤ) (mid : l+r = 2*m) (L : optimum ok w a b stay l x)
    (M : optimum ok w a b stay m y) (R : optimum ok w a b stay r z) :
    2*y ≤ x+z := by
  obtain ⟨f,hf,rfl⟩ := L.1
  obtain ⟨g,hg,rfl⟩ := R.1
  obtain ⟨u,v,hu,hv,e⟩ := balance ok w a b stay l m r mid f g hf hg
  exact (by rw [two_mul, ← e]; exact add_le_add (M.2 u hu) (M.2 v hv))

theorem monotoneCapacity (ok : I → P → Prop) (stay : P) (l r : ℤ) (h : l ≤ r)
    (f : I → P) (hf : works ok stay l f) : works ok stay r f := by
  exact ⟨hf.1,fun p hp => (hf.2 p hp).trans h⟩

end BranchDLT
