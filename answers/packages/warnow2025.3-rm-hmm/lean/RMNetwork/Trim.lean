module
public import RMNetwork.Shape
import Mathlib.Tactic
@[expose] public noncomputable section
namespace RMNetwork
open Finset Filter
open scoped Classical

namespace Arbor

variable {X V W : Type} {A : Arbor X V} {B : Arbor X W} {u v w a b : V} {x y z : X}

def Reduce (A : Arbor X V) (x y : X) (u v : V) : Prop :=
  (u = v ∧ A.Cherry x y u) ∨ A.Hybrid x y u v

def trim (A : Arbor X V) (x y : X) (u v : V) : Arbor X V where
  live a := A.live a ∧ a ≠ A.tip x ∧ a ≠ A.tip y
  used z := A.used z ∧ (z ≠ y ∨ u ≠ v)
  root := A.root
  tip z := if z = x then u else if z = y then v else A.tip z
  edge a b := A.edge a b ∧ a ≠ u ∧ a ≠ v
  rank := A.rank

lemma Reduce.pair (e : A.Reduce x y u v) : A.Pair x y :=
  e.elim (fun c => c.2.1) (fun c => c.1)

lemma Reduce.left (e : A.Reduce x y u v) : A.edge u (A.tip x) :=
  e.elim (fun c => c.2.2.left) (fun c => c.2.1.left)

lemma Reduce.right (e : A.Reduce x y u v) : A.edge v (A.tip y) := by
  rcases e with ⟨rfl,c⟩|c
  · exact c.2.right
  · exact c.2.2.2

lemma Reduce.eq (e : A.Reduce x y u v) (h : A.Sound) : u = v ↔ A.Cherry x y u := by
  rcases e with ⟨rfl,c⟩|c
  · exact iff_of_true rfl c
  · exact iff_of_false (h.ne c.2.1.right) fun d =>
      h.ne c.2.1.right ((h.tipStem c.1.2.1 d.2.right).2 _ c.2.2.2).symm

lemma Reduce.kept (e : A.Reduce x y u v) (h : A.Sound) :
    (A.trim x y u v).live u ∧ (A.trim x y u v).live v :=
  ⟨⟨(h.closed e.left).1,h.internal e.pair.1 e.left,h.internal e.pair.2.1 e.left⟩,
    ⟨(h.closed e.right).1,h.internal e.pair.1 e.right,h.internal e.pair.2.1 e.right⟩⟩

lemma Reduce.first (e : A.Reduce x y u v) : (A.trim x y u v).used x :=
  ⟨e.pair.1,.inl e.pair.2.2⟩

lemma Reduce.second (e : A.Reduce x y u v) (ne : u ≠ v) : (A.trim x y u v).used y :=
  ⟨e.pair.2.1,.inr ne⟩

lemma Reduce.tx (_e : A.Reduce x y u v) : (A.trim x y u v).tip x = u := by
  simp [trim]

lemma Reduce.ty (e : A.Reduce x y u v) : (A.trim x y u v).tip y = v := by
  simp [trim,e.pair.2.2.symm]

end Arbor
end RMNetwork
