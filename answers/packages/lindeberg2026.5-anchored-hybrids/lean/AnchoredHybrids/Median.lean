module

public import AnchoredHybrids.Shadows
public import AnchoredHybrids.Cost

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

abbrev Avoid2 (g : DAG V) (a b u t : V) := Walk g (fun v => v ≠ a ∧ v ≠ b) u t

def Majority (g : DAG V) (t : V × V × V) (u : V) :=
  ∀ P : V → Prop, SingleDelete P → P u →
    (Walk g P u t.1 ∧ Walk g P u t.2.1) ∨ (Walk g P u t.1 ∧ Walk g P u t.2.2) ∨
      (Walk g P u t.2.1 ∧ Walk g P u t.2.2)

lemma same_majority {t : V × V × V} (hx : Majority g t x) (hy : Majority g t y) :
    Together g x y := by
  intro P h hp hq
  rcases hx P h hp with ⟨x₁,x₂⟩ | ⟨x₁,x₃⟩ | ⟨x₂,x₃⟩ <;>
    rcases hy P h hq with ⟨y₁,y₂⟩ | ⟨y₁,y₃⟩ | ⟨y₂,y₃⟩ <;>
      first | exact x₁.join y₁.flip | exact x₂.join y₂.flip | exact x₃.join y₃.flip

lemma escaped (ha : Avoid2 g a b u x) :
    Linked g u x ∧ x ∉ shadow g W u a ∧ x ∉ shadow g W u b := by
  refine ⟨Walk.relax ha (fun _ _ => trivial),?_,?_⟩
  · exact fun hx => (mem_shadow.mp hx).2.2 (Walk.relax ha (fun _ h => h.1))
  exact fun hx => (mem_shadow.mp hx).2.2 (Walk.relax ha (fun _ h => h.2))

lemma largest_shadow [Fintype V] (hw : u ∉ W) (hx : x ∈ W) (hl : Linked g u x) :
    ∃ a, a ≠ u ∧ x ∈ shadow g W u a ∧
      ∀ c, c ≠ u → x ∈ shadow g W u c → shadow g W u c ⊆ shadow g W u a := by
  have xn : x ≠ u := fun he => hw (he ▸ hx)
  let A := univ.filter fun a => a ≠ u ∧ x ∈ shadow g W u a
  have ne : A.Nonempty := by
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,xn,mem_shadow.mpr ⟨hx,hl,only_if_off xn⟩⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_maximalFor (shadow g W u) A ne
  obtain ⟨_,nu,xa⟩ := mem_filter.mp ha
  refine ⟨a,nu,xa,fun c nc xc => ?_⟩
  rcases overlap_nested nu xa xc with h | h
  · exact hmax (mem_filter.mpr ⟨mem_univ _,nc,xc⟩) h
  exact h

lemma majority_of_shadows (lx : Linked g u x) (ly : Linked g u y) (lz : Linked g u z)
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (h : ∀ c, c ≠ u → x ∈ shadow g W u c → y ∉ shadow g W u c ∧ z ∉ shadow g W u c)
    (k : ∀ c, c ≠ u → y ∈ shadow g W u c → z ∉ shadow g W u c) :
    Majority g (x,y,z) u := by
  intro P hs hu
  by_cases all : ∀ v, P v
  · exact .inl ⟨Walk.relax lx (fun v _ => all v),Walk.relax ly (fun v _ => all v)⟩
  push Not at all
  obtain ⟨c,hc⟩ := all
  have ne := fun he : c = u => hc (he ▸ hu)
  have take (v : V) (hv : v ∈ W) (lv : Linked g u v) (hn : v ∉ shadow g W u c) :
      Walk g P u v := by
    have p : Off g c u v := by_contra fun hp => hn (mem_shadow.mpr ⟨hv,lv,hp⟩)
    exact Walk.relax p (fun _ ht => hs.keep hc ht)
  by_cases xb : x ∈ shadow g W u c
  · exact .inr (.inr ⟨take _ hy ly (h c ne xb).1,take _ hz lz (h c ne xb).2⟩)
  by_cases yb : y ∈ shadow g W u c
  · exact .inr (.inl ⟨take _ hx lx xb,take _ hz lz (k c ne yb)⟩)
  exact .inl ⟨take _ hx lx xb,take _ hy ly yb⟩

lemma majority_or_region [Fintype V] (hw : u ∉ W) (hx : x ∈ W) (lx : Linked g u x) :
    (∃ t ∈ W ×ˢ W ×ˢ W, Majority g t u) ∨
    ∃ a b, a ≠ u ∧ b ≠ u ∧ ∀ v ∈ W, ¬ Avoid2 g a b u v := by
  by_cases sep : ∃ a b, a ≠ u ∧ b ≠ u ∧ ∀ v ∈ W, ¬ Avoid2 g a b u v
  · exact .inr sep
  push Not at sep
  obtain ⟨a,na,_,ha⟩ := largest_shadow hw hx lx
  obtain ⟨y,hy,py⟩ := sep a a na na
  obtain ⟨ly,yna,_⟩ := escaped (W:=W) py
  obtain ⟨b,nb,_,hb⟩ := largest_shadow hw hy ly
  obtain ⟨z,hz,pz⟩ := sep a b na nb
  obtain ⟨lz,zna,znb⟩ := escaped (W:=W) pz
  refine .inl ⟨(x,y,z),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,
    majority_of_shadows lx ly lz hx hy hz ?_ ?_⟩
  · exact fun c nc xc => ⟨fun yc => yna (ha c nc xc yc),fun zc => zna (ha c nc xc zc)⟩
  exact fun c nc yc zc => znb (hb c nc yc zc)

end Proof

end AnchoredHybridsDraft
