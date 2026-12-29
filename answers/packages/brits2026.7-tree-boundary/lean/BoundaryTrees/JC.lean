module

public import BoundaryTrees.Assembly

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

variable {X : Type} [Fintype X] [DecidableEq X] {C C' : Cycle X} {D : Law}
variable {b : CycleData C} {x y z w o : X} {i j : Fin C.n} {I : Finset (Fin C.n)}
variable {H : Layout X o} {c : H.Data} {a : Finset X → Spectrum} {g h : X → Character}
variable {p q r t : Character} {s : Finset X}

def Cycle.blank (C : Cycle X) : CycleData C := ⟨1/2,identity,identity,fun _ => identity⟩

lemma Cycle.blank_core (C : Cycle X) (g : X → Character) : C.blank.core g = 1 := by
  simp [CycleData.core,CycleData.A,CycleData.B,Cycle.blank,factor,identity]

lemma Cycle.blank_active (C : Cycle X) (d : D.strict = false) : C.blank.active D := by
  have i := Law.accept_id d
  exact ⟨by change 0 < (1:ℝ)/2;norm_num,by change (1:ℝ)/2 < 1;norm_num,i,i,fun _ => i⟩

/-- `lem:lift` Every base signal lifts by identity assignments. -/
theorem Proof.lift {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (d : D.strict = false) :
    D.slice H.base.sides one ⊆ H.image D := by
  rintro _ ⟨a,u,rfl⟩
  refine ⟨fun i => (H.cycle i).blank,a,⟨u,fun _ => Cycle.blank_active _ d⟩,?_⟩
  funext g
  simp [Layout.signal,Cycle.blank_core]

lemma CycleData.active.no_sides (u : b.active D) (m : D.model = .JC) (n : b.reduced i)
    (q : canonical o C.hub ≠ s) : b.insert o i s = identity := by
  have e := u.jc m n.1
  have g (r) := u.base.recover.at_one (s := r) (by rw [e];rfl)
  have l : b.L = identity := funext (fun h => (g h).1)
  have r : b.R = identity := funext (fun h => (g h).2.1)
  funext h
  simp [CycleData.insert,atCut,q,l,r,identity]

/-- `cor:jc` The tree-valued part of an active JC layout equals its base tree model. -/
theorem Proof.jc {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (H : Layout X o) (D : Law) (d : D.strict = false) (m : D.model = .JC) :
    H.image D ∩ {Q | singleTree o D Q} = D.slice H.base.sides one := by
  ext Q
  constructor
  · rintro ⟨⟨c,a,h,rfl⟩,t⟩
    obtain ⟨k,f,n⟩ := (Proof.criterion H D D d c a h).mp t
    refine (Proof.specified H D D c a h H.base).mpr ⟨k,f,fun s => ?_⟩
    unfold Law.admits
    split
    · exact n s
    next y =>
      have j (i) := (h.2 i).no_sides (s := s) (o := o) m (f i) (fun e => y (e ▸ H.hubs i))
      funext p
      simp [Layout.joined,j,(h.1 s).out y,identity]
  intro h
  exact ⟨Proof.lift H D d h,H.base,h⟩

lemma under_tree (z : D.strict = false) {S T : TreeSplits X o} (m : S.sides ⊆ T.sides) :
    D.slice S.sides one ⊆ D.slice T.sides one := by
  have e := Proof.tree_intersection D z S T
  rw [inter_eq_left.mpr m] at e
  intro Q h
  have u : Q ∈ D.slice S.sides one ∩ D.slice T.sides one := by rw [e];exact h
  exact u.2

/-- `cor:display` A family of frozen layouts gives the union over displayed trees
when its base splits refine to those trees and every displayed tree is attained. -/
theorem Proof.displayed {X : Type} [Fintype X] [DecidableEq X] {o : X}
    (P : Set (Layout X o)) (F : Set (TreeSplits X o))
    (up : ∀ H ∈ P, ∃ T ∈ F, H.base.sides ⊆ T.sides)
    (full : ∀ T ∈ F, ∃ H ∈ P, H.base = T)
    (D : Law) (d : D.strict = false) (m : D.model = .JC) :
    {Q | ∃ H ∈ P, Q ∈ H.image D} ∩ {Q | singleTree o D Q} =
    {Q | ∃ T ∈ F, Q ∈ D.slice T.sides one} := by
  ext Q
  constructor
  · rintro ⟨⟨H,v,u⟩,j⟩
    obtain ⟨T,h,k⟩ := up H v
    exact ⟨T,h,under_tree (S := H.base) (T := T) d k ((Proof.jc H D d m) ▸
      (show Q ∈ H.image D ∩ {Q | singleTree o D Q} from ⟨u,j⟩))⟩
  rintro ⟨T,b,u⟩
  obtain ⟨H,v,rfl⟩ := full T b
  exact ⟨⟨H,v,Proof.lift H D d u⟩,H.base,u⟩

end
end BoundaryTrees
