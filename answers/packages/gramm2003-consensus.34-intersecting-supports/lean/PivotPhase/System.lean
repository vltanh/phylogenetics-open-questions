module
public import PivotPhase.Local
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PivotPhase
open Finset
open scoped Classical

variable {X R : Type*} {D : Petal X R} {c : X → Bool}

theorem reduction {J : Type*} (F : J → Petal X R)
    (A : ∀ j, samples (F j)) (kept : ∀ j x, (F j).next x → (F j).shared x)
    (link : ∀ j k x, j ≠ k → (F j).shared x →
      (F k).shared x ∨ live (F k) x → live (F j) x) :
    (∃ c, ∀ j, pins (F j) c ∧ safe (F j) c) ↔
    (∃ d, ∀ j, pins (F j) d ∧ signed (F j) d) := by
  have L (j) := bound (A j) (kept j)
  constructor
  · rintro ⟨c,h⟩
    have sub (j) := complete (L j) (h j).1 ((test (L j) (h j).1).mp (h j).2)
    choose d fix g using sub
    let need (x : X) (j : J) := (F j).shared x ∧ ¬live (F j) x
    let u (x : X) := if e : ∃ j, need x j then d e.choose x else c x
    have eq (j x) (sx : (F j).shared x) : u x = d j x := by
      unfold u
      split
      · rename_i h
        obtain ⟨a,b⟩ := h.choose_spec
        have e : h.choose = j := by
          by_contra ne
          exact b (link _ _ _ ne a (Or.inl sx))
        rw [e]
      · rename_i h
        exact (fix j x (by by_contra n; exact h ⟨j,sx,n⟩)).symm
    refine ⟨u,fun j => ⟨?_,?_,?_⟩⟩
    · intro r x hit
      have p : live (F j) x := Or.inr ⟨r,hit⟩
      have a : ¬∃ k, need x k := by
        rintro ⟨k,xk,nk⟩
        by_cases e : k = j
        · exact nk (e.symm ▸ p)
        · exact nk (link k j x e xk (Or.inr p))
      unfold u
      rw [dite_eq_right a]
      exact (h j).1 r x hit
    · intro x y ne a b
      rw [eq j x a,eq j y b]
      exact (g j).1 x y ne a b
    · intro x a r b
      rw [eq j x ((a x).mpr rfl)]
      exact (g j).2 x a r b
  · rintro ⟨c,h⟩
    exact ⟨c,fun j => ⟨(h j).1, (test (L j) (h j).1).mpr
      (sound (L j) (h j).1 (h j).2)⟩⟩

theorem edge (a b : Bool) : a ≠ b ↔ ∃ t : Bool, t = a ∧ t ≠ b := by
  simp

theorem gate (a : Bool) (Q : R → Prop) (bits : R → Bool) :
    (∀ r, Q r → a ≠ bits r) ↔ (∃ t : Bool, a ≠ t ∧ ∀ r, Q r → t = bits r) := by
  constructor
  · intro h
    refine ⟨!a,by simp,fun r hr => ?_⟩
    have e := h r hr
    cases a <;> cases b : bits r <;> simp_all
  · rintro ⟨t,e,h⟩ r hr
    rw [← h r hr]
    exact e

end PivotPhase
