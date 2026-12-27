module

public import CuttableEncoding.CardDefs

set_option autoImplicit false

@[expose] public section

namespace CuttableEncodingProof

open CuttableEncoding

namespace Parse

open Poles Kernel

variable {X : Type} {P Q : Poles X} {a b c d : X} {s t : Bool}

lemma unique (h : P.Compare a b) (f : P.Trace Q s a b) (g : P.Trace Q t a b) : s = t := by
  obtain ⟨v,h⟩ := h
  have e := f.2.2.2.symm.trans g.2.2.2
  rw [h] at e
  cases v <;> simp [Flip] at e <;> exact e

lemma any (h : ¬P.Compare a b) (f : P.Trace Q s a b) (t : Bool) : P.Trace Q t a b := by
  refine ⟨f.1,f.2.1,f.2.2.1,?_⟩
  rw [f.2.2.2]
  cases e : P.order a b with
  | none => rfl
  | some v => exact (h ⟨v,e⟩).elim

lemma separated (h : P.OpenCards Q) (e : P.DistinctArms a b c d)
    (f : P.Trace Q s a b) (g : P.Trace Q t c d) : s = t := by
  obtain ⟨i,hi⟩ := e.1
  obtain ⟨j,hj⟩ := e.2.1
  have eq := h.2 _ _ _ _ e
  rw [f.2.2.2,g.2.2.2,hi,hj] at eq
  cases i <;> cases j <;> cases s <;> cases t <;> simp [Flip] at *

lemma signs (h : P.OpenCards Q) (e : P.Compare a b) (w : P.Compare c d)
    (f : P.Trace Q s a b) (g : P.Trace Q t c d) : s = t := by
  by_cases r : P.DistinctArms a b c d
  · exact separated h r f g
  have cross : ∃ x, (x = a ∨ x = b) ∧ ∃ y, (y = c ∨ y = d) ∧ P.Compare x y := by
    by_contra! n
    exact r ⟨e,w,n⟩
  obtain ⟨x,hx,y,hy,p⟩ := cross
  obtain ⟨s',q⟩ := h.1 a b y
  obtain ⟨t',r⟩ := h.1 c d x
  have hs := unique e f (q a (by simp) b (by simp))
  have ht := unique w g (r c (by simp) d (by simp))
  rw [hs,ht]
  exact unique p (q x (by grind) y (by simp)) (r x (by simp) y (by grind))

end Parse

theorem open_pole_encoding {X : Type} (P Q : Poles X) (h : P.OpenCards Q) :
    ∃ s, ∀ a b, P.Trace Q s a b := by
  have pair (a b : X) : ∃ t, P.Trace Q t a b := by
    obtain ⟨t,g⟩ := h.1 a b a
    exact ⟨t,g _ (Or.inl rfl) _ (Or.inr (Or.inl rfl))⟩
  by_cases e : ∃ a b, P.Compare a b
  · obtain ⟨a,b,w⟩ := e
    obtain ⟨s,hs⟩ := pair a b
    refine ⟨s,fun x y => ?_⟩
    obtain ⟨t,ht⟩ := pair x y
    by_cases v : P.Compare x y
    · rwa [Parse.signs h w v hs ht]
    exact Parse.any v ht _
  push Not at e
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice (fun a => Classical.axiomOfChoice (pair a))
  exact ⟨false,fun a b => Parse.any (e a b) (hs a b) _⟩

end CuttableEncodingProof
