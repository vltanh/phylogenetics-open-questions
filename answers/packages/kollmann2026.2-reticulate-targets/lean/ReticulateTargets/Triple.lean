module

public import ReticulateTargets.Shapes

set_option autoImplicit false

@[expose] public section

namespace ReticulateTargets
open Finset Relation

noncomputable section

open scoped Classical

open Network

variable {B T X Y Z W U V K : Network} {x y z : ℕ} {S I J O L : List Pair}
    {m n l : ℕ}

def triple (B : Network) (x : ℕ) (X : Network) (y : ℕ) (Y : Network) (z : ℕ) (Z : Network) :=
  (double B x X y Y).fill z Z

def include3 (T : Network) (x : ℕ) (U : Network) (y : ℕ) (V : Network) (z : ℕ) (K : Network) :=
  (embed T x U y V).plug z K

structure Triple (B : Network) (x : ℕ) (X : Network) (y : ℕ) (Y : Network)
    (z : ℕ) (Z : Network) : Prop extends Double B x X y Y where
  last : Z.Binary
  xz : x ≠ z
  yz : y ≠ z
  z_in : z ∈ B.leaves
  third : (double B x X y Y).Link z Z

namespace Triple
variable (d : Triple B x X y Y z Z)
include d

lemma binary : (triple B x X y Y z Z).Binary := d.third.binary d.toDouble.binary d.last

lemma at_z (t : B.Display T) (u : X.Display U) (v : Y.Display V) :
    z ∈ (embed T x U y V).leaves ↔ z ∈ T.leaves := by
  have a := d.first.plug d.top d.left t u
  have m := d.first.next_leaf d.xz.symm d.z_in
  exact (d.second.other_leaf a v d.yz.symm m).trans
    (d.first.other_leaf t u d.xz.symm d.z_in)

lemma include_display (t : B.Display T) (u : X.Display U) (v : Y.Display V) (k : Z.Display K) :
    (triple B x X y Y z Z).Display (include3 T x U y V z K) :=
  d.third.plug d.toDouble.binary d.last (d.embed_display t u v) k

lemma include_cases (w : (triple B x X y Y z Z).Display W) :
    ∃ T U V K, B.Display T ∧ X.Display U ∧ Y.Display V ∧ Z.Display K ∧
      W = include3 T x U y V z K := by
  obtain ⟨P,K,p,k,rfl⟩ := d.third.unplug d.toDouble.binary d.last w
  obtain ⟨T,U,V,t,u,v,rfl⟩ := d.embed_cases p
  exact ⟨T,U,V,K,t,u,v,k,rfl⟩

lemma build (o : MinimalReduction B O) (i : MinimalReduction X I)
    (j : MinimalReduction Y J) (k : MinimalReduction Z L) :
    ∃ S, MinimalReduction (triple B x X y Y z Z) S ∧
      ∀ T U V K, B.Display T → X.Display U → Y.Display V → Z.Display K →
        Reduced B T O true → (x ∈ T.leaves → Reduced X U I true) →
        (y ∈ T.leaves → Reduced Y V J true) → (z ∈ T.leaves → Reduced Z K L true) →
        Reduced (triple B x X y Y z Z) (include3 T x U y V z K) S true := by
  obtain ⟨P,m,r⟩ := d.toDouble.build o i j
  have g := compose z d.last k m
  refine ⟨_,(g.full d.toDouble.binary d.last d.third).1,?_⟩
  intro T U V K t u v a b h c f
  exact g.plug_yes d.third d.toDouble.binary d.last (d.embed_display t u v) a
    (r _ _ _ t u v true b h c) (fun e => f ((d.at_z t u v).mp e))

lemma decode (m : MinimalReduction (triple B x X y Y z Z) S) :
    ∃ O I J L, MinimalReduction B O ∧ MinimalReduction X I ∧ MinimalReduction Y J ∧
      MinimalReduction Z L ∧ ∀ T U V K, B.Display T → X.Display U → Y.Display V →
        Z.Display K → T.arcs ≠ ∅ →
        Reduced (triple B x X y Y z Z) (include3 T x U y V z K) S false →
          Reduced B T O false ∧ (x ∈ T.leaves → Reduced X U I true) ∧
          (y ∈ T.leaves → Reduced Y V J true) ∧ (z ∈ T.leaves → Reduced Z K L true) := by
  obtain ⟨L,P,q⟩ := d.third.factor d.toDouble.binary d.last m
  obtain ⟨k,p⟩ := q.rows d.toDouble.binary d.last
  obtain ⟨O,I,J,o,i,j,f⟩ := d.toDouble.decode p
  refine ⟨_,_,_,_,o,i,j,k,?_⟩
  intro T U V K t u v a n h
  have e := d.embed_display t u v
  have ne : (embed T x U y V).arcs ≠ ∅ := plug_large (plug_large n _ _) _ _
  obtain ⟨g,c⟩ := q.plug_need d.third d.toDouble.binary d.last e a (Or.inr ne) h
  obtain ⟨s,r,l⟩ := f _ _ _ t u v false (Or.inr n) g
  exact ⟨s,r,l,fun eq => c ((d.at_z t u v).mpr eq)⟩

end Triple

end
end ReticulateTargets
