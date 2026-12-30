module

public import AnchoredHybrids.SizeDefs

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

variable {I X V : Type*}

inductive Listed [Fintype I] [DecidableEq I] [PartialOrder I] [DecidableLE I]
    (m : X → Finset I) : Key I X → Key I X → Prop
  | member (i : I) (x : LeafLabel I X) (h : i ∈ Augmented m x) :
      Listed m s(x,x) (rowKey i)
  | exclude (i : I) (x : LeafLabel I X) (h : i ∉ Augmented m x) :
      Listed m (rowKey i) s(anchor i false,x)
  | above (i j : I) (h : i < j) : Listed m (rowKey i) (rowKey j)

def Peer [DecidableEq V] (g : DAG V) (x y : V) : Prop :=
  ReflTransGen (fun a b => Edge g a b ∨ Edge g b a) x y ∧
  ∀ z, x ≠ z → y ≠ z →
    ReflTransGen (fun a b => a ≠ z ∧ b ≠ z ∧ (Edge g a b ∨ Edge g b a)) x y

noncomputable def pairLevel [Fintype V] [DecidableEq V] (g : DAG V) : ℕ := by
  classical
  exact (univ.filter (fun e : V × V => e.1 ≠ e.2 ∧ Peer g e.1 e.2)).sup fun e =>
    (univ.filter (fun v => Hybrid g v ∧ Peer g v e.1 ∧ Peer g v e.2)).card

end AnchoredHybridsDraft
