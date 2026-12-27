module

public import BlockCover.Couple

set_option autoImplicit false

@[expose] public section

namespace BlockCover
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y W U V : Network} {x y : ℕ} {s c : Bool} {S I J O : List Pair}
    {m n : ℕ}

def double (B : Network) (x : ℕ) (X : Network) (y : ℕ) (Y : Network) :=
  (B.fill x X).fill y Y

def embed (T : Network) (x : ℕ) (U : Network) (y : ℕ) (V : Network) :=
  (T.plug x U).plug y V

structure Double (B : Network) (x : ℕ) (X : Network) (y : ℕ) (Y : Network) : Prop where
  top : B.Binary
  left : X.Binary
  right : Y.Binary
  ne : x ≠ y
  y_in : y ∈ B.leaves
  first : B.Link x X
  second : (B.fill x X).Link y Y

namespace Double
variable (d : Double B x X y Y)
include d

lemma leftBinary : (B.fill x X).Binary := d.first.binary d.top d.left
lemma binary : (double B x X y Y).Binary := d.second.binary d.leftBinary d.right

lemma embed_display (t : B.TreeDisplay T) (u : X.TreeDisplay U) (v : Y.TreeDisplay V) :
    (double B x X y Y).TreeDisplay (embed T x U y V) :=
  d.second.plug d.leftBinary d.right (d.first.plug d.top d.left t u) v

lemma embed_cases (w : (double B x X y Y).TreeDisplay W) :
    ∃ T U V, B.TreeDisplay T ∧ X.TreeDisplay U ∧ Y.TreeDisplay V ∧ W = embed T x U y V := by
  obtain ⟨P,V,p,v,rfl⟩ := d.second.unplug d.leftBinary d.right w
  obtain ⟨T,U,t,u,rfl⟩ := d.first.unplug d.top d.left p
  exact ⟨T,U,V,t,u,v,rfl⟩

lemma build (o : MinimalReduction B O) (i : MinimalReduction X I) (j : MinimalReduction Y J) :
    ∃ S, MinimalReduction (double B x X y Y) S ∧
      ∀ T U V, B.TreeDisplay T → X.TreeDisplay U → Y.TreeDisplay V →
        ∀ s, Reduced B T O s → (x ∈ T.leaves → Reduced X U I true) →
          (y ∈ T.leaves → Reduced Y V J true) →
          Reduced (double B x X y Y) (embed T x U y V) S s := by
  have f := compose x d.left i o
  have g := compose y d.right j (f.full d.top d.left d.first).1
  refine ⟨_,(g.full d.leftBinary d.right d.second).1,?_⟩
  intro T U V t u v s r a b
  exact g.plug_yes d.second d.leftBinary d.right (d.first.plug d.top d.left t u) v
    (f.plug_yes d.first d.top d.left t u r a)
    (fun e => b ((d.first.other_leaf t u d.ne.symm d.y_in).mp e))

lemma decode (m : MinimalReduction (double B x X y Y) S) :
    ∃ O I J, MinimalReduction B O ∧ MinimalReduction X I ∧ MinimalReduction Y J ∧
      ∀ T U V, B.TreeDisplay T → X.TreeDisplay U → Y.TreeDisplay V →
        ∀ s, (s = true ∨ T.arcs ≠ ∅) → Reduced (double B x X y Y) (embed T x U y V) S s →
          Reduced B T O s ∧ (x ∈ T.leaves → Reduced X U I true) ∧
            (y ∈ T.leaves → Reduced Y V J true) := by
  obtain ⟨J,K,g⟩ := d.second.factor d.leftBinary d.right m
  obtain ⟨j,k⟩ := g.rows d.leftBinary d.right
  obtain ⟨I,O,f⟩ := d.first.factor d.top d.left k
  obtain ⟨i,o⟩ := f.rows d.top d.left
  refine ⟨_,_,_,o,i,j,?_⟩
  intro T U V t u v s n r
  have ht := d.first.plug d.top d.left t u
  obtain ⟨hr,b⟩ := g.plug_need d.second d.leftBinary d.right ht v
    (n.imp_right fun e => plug_large e _ _) r
  obtain ⟨a,z⟩ := f.plug_need d.first d.top d.left t u n hr
  exact ⟨a,z,fun e => b ((d.first.other_leaf t u d.ne.symm d.y_in).mpr e)⟩

end Double

end
end BlockCover
