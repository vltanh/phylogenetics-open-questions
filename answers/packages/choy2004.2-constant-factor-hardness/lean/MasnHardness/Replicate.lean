module

public import MasnHardness.Rig

set_option autoImplicit false

@[expose] public section

namespace MasnHardnessChallenge
noncomputable section
open Finset
open scoped Classical

variable {X : Type} {E : X → X → Prop} {q : ℕ}

abbrev Clone (X : Type) := X × Bool × Bool

structure Loopless (E : X → X → Prop) : Prop where
  symm : ∀ i j, E i j → E j i
  ir : ∀ i, ¬ E i i

def Independent (E : X → X → Prop) (A : Finset X) := ∀ i ∈ A, ∀ j ∈ A, ¬ E i j

def independence [Fintype X] (E : X → X → Prop) :=
  (univ.powerset.filter (Independent E)).sup Finset.card

def cloneWire (E : X → X → Prop) (p : Clone X × Clone X) : Clone X × Clone X :=
  let u := p.1
  let v := p.2
  ((v.1, v.2.1, if E u.1 v.1 ∨ u.2.1 ≠ v.2.1 then u.2.2 else !u.2.2),
    (u.1, u.2.1, v.2.2))

def clonePeer (u : Clone X) : Clone X := (u.1,u.2.1,!u.2.2)

def conflict (E : X → X → Prop) (u v : Clone X) :=
  (E u.1 v.1 ∨ u.2.1 ≠ v.2.1) ↔ u.2.2 = v.2.2

lemma wire_inv (h : Loopless E) : Function.Involutive (cloneWire E) := by
  rintro ⟨⟨x,a,b⟩,⟨y,c,d⟩⟩
  have eq : E y x ∨ c ≠ a ↔ E x y ∨ a ≠ c :=
    or_congr ⟨h.symm _ _,h.symm _ _⟩ ne_comm
  simp only [cloneWire,eq]
  split <;> simp

lemma peer_inv : Function.Involutive (clonePeer (X:=X)) := by
  intro x
  simp [clonePeer]

lemma conflict_symm (h : Loopless E) {u v : Clone X} (g : conflict E u v) :
    conflict E v u :=
  (or_congr ⟨h.symm _ _,h.symm _ _⟩ ne_comm).trans (g.trans eq_comm)

lemma conflict_no (h : Loopless E) (u : Clone X) : ¬conflict E u u := by
  simp [conflict,h.ir]

lemma forward_wire (E : X → X → Prop) (u v : Clone X) :
    conflict E u (cloneWire E (u,v)).1 := by
  by_cases c : E u.1 v.1 ∨ u.2.1 ≠ v.2.1 <;> simp only [conflict,cloneWire,c] <;>
    cases u.2.2 <;> simp

lemma conflict_wire {u v : Clone X} (g : conflict E u v) : (cloneWire E (u,v)).1 = v := by
  rcases u with ⟨x,a,b⟩
  rcases v with ⟨y,c,d⟩
  simp only [conflict] at g
  simp only [cloneWire,g]
  cases b <;> cases d <;> simp

namespace LiteralCase

variable (f : Slot q ≃ Clone X) (h : Loopless E)

def wireEquiv (f : Slot q ≃ Clone X) (h : Loopless E) :
    (Slot q × Slot q) ≃ (Slot q × Slot q) :=
  (Equiv.prodCongr f f).trans ((Function.Involutive.toPerm _ (wire_inv h)).trans
    (Equiv.prodCongr f.symm f.symm))

def pairing (f : Slot q ≃ Clone X) : Slot q ≃ Slot q :=
  f.trans ((Function.Involutive.toPerm _ peer_inv).trans f.symm)

lemma wire_left (i j : Slot q) :
    f (wireEquiv f h (i,j)).1 = (cloneWire E (f i,f j)).1 :=
  f.apply_symm_apply _

lemma wire_right (i j : Slot q) :
    f (wireEquiv f h (i,j)).2 = (cloneWire E (f i,f j)).2 :=
  f.apply_symm_apply _

lemma pairing_eq (i : Slot q) : f (pairing f i) = clonePeer (f i) := f.apply_symm_apply _

lemma no_repeat (hq : 0 < q) (i : Slot q) :
    wireEquiv f h (i,Fin.last q) ≠ (pairing f i,0) := by
  intro e
  have p := wire_left f h i (Fin.last q)
  have g := wire_right f h i (Fin.last q)
  rw [e,pairing_eq] at p
  rw [e] at g
  have u : f (Fin.last q) = f 0 := by
    simp only [cloneWire,clonePeer,Prod.mk.injEq] at p g
    rw [g]
    exact Prod.ext p.1.symm (Prod.ext p.2.1.symm rfl)
  exact hq.ne' (congrArg Fin.val (f.injective u))

lemma relation_iff (i j : Slot q) :
    (∃ k, (wireEquiv f h (i,k)).1 = j) ↔ conflict E (f i) (f j) := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [wire_left]
    exact forward_wire E _ _
  · intro g
    exact ⟨j,f.injective ((wire_left f h _ _).trans (conflict_wire g))⟩

def replicate (f : Slot q ≃ Clone X) (h : Loopless E) (hq : 0 < q) : Switch q where
  wires := wireEquiv f h
  peer := pairing f
  side := by
    intro i
    apply f.injective
    rw [wire_left,pairing_eq]
    simp [cloneWire,clonePeer,h.ir]
  distinct := no_repeat f h hq
  symmetric := fun i j t =>
    (relation_iff f h j i).mpr (conflict_symm h ((relation_iff f h i j).mp t))

end LiteralCase

end
end MasnHardnessChallenge
