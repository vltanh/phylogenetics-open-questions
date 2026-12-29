module

public import AnchoredHybrids.Thin

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {V : Type*} [DecidableEq V] {g h : DAG V} {u v w x y z a b c : V}
  {W S T : Finset V}

open scoped Classical

def Internal (g : DAG V) (S : Finset V) :=
  ∀ ⦃x y⦄, Edge g x y → x ∈ S ∧ y ∈ S

lemma Internal.on_path (h : Internal g S) (hx : x ∈ S) (p : Descends g x y) : y ∈ S := by
  rcases ReflTransGen.cases_tail p with he | ⟨_,_,e⟩
  · exact he ▸ hx
  exact (h e).2

lemma internal_thin (g : DAG V) (S : Finset V) : Internal (thin g S) S :=
  fun _ _ e => thin_inside e

def Barrier (g : DAG V) (T : Finset V) (w : V) : Prop :=
  ∀ ⦃x y z⦄, Edge (thin g T) x y → Descends g x z → Descends g z y →
    z ∉ T → x = w ∨ y = w

lemma direct_if (e : Edge (thin g T) x y)
    (h : ∀ z, Descends g x z → Descends g z y → z ∈ T) : Edge g x y := by
  obtain ⟨z,p,f⟩ := thin_parent e
  have q : Descends g z y := .single f
  have he := (gap_cases e (h z p q) p q).resolve_right (edge_ne f)
  exact he ▸ f

lemma Barrier.direct (hb : Barrier g T w) (e : Edge (thin g T) x y)
    (hx : x ≠ w) (hy : y ≠ w) : Edge g x y := by
  refine direct_if e ?_
  intro z p q
  by_contra hn
  exact hy ((hb e p q hn).resolve_left hx)

lemma parent_unchanged (e : Edge (thin g T) x y) (p : Descends g x z)
    (hz : z ∈ T) (f : Edge g z y) : z = x :=
  (gap_cases e hz p (.single f)).resolve_right (edge_ne f)

lemma Barrier.no_growth (hb : Barrier g T w) (hw : ¬ Hybrid (thin g T) w)
    (v : V) (hv : Hybrid (thin g T) v) : Hybrid g v := by
  obtain ⟨x,y,e,f,ne⟩ := hybrid_edge_iff.mp hv
  obtain ⟨a,pa,fa⟩ := thin_parent e
  obtain ⟨b,pb,fb⟩ := thin_parent f
  refine hybrid_edge_iff.mpr ⟨a,b,fa,fb,?_⟩
  rintro rfl
  apply ne
  by_cases ha : a ∈ T
  · exact (parent_unchanged e pa ha fa).symm.trans (parent_unchanged f pb ha fb)
  have hne : v ≠ w := fun he => hw (he ▸ hv)
  exact ((hb e pa (.single fa) ha).resolve_right hne).trans
    ((hb f pb (.single fb) ha).resolve_right hne).symm

lemma thin_survive (e : Edge (thin g T) x y) {P : V → Prop}
    (hs : SingleDelete P) (hz : z ∈ T) (hw : ¬ P z)
    (hx : P x) (hy : P y) : Walk g P x y := by
  refine directed_walk (thin_down e) ?_
  intro u p q
  apply hs.keep hw
  rintro rfl
  rcases gap_cases e hz p q with hu | hu
  · exact hw (hu ▸ hx)
  exact hw (hu ▸ hy)

lemma Barrier.preserve (hb : Barrier g T w) (hw : ¬ Hybrid (thin g T) w)
    (hx : Hybrid (thin g T) x) (hy : Hybrid (thin g T) y)
    (h : Together (thin g T) x y) : Together g x y := by
  intro P hs px py
  by_cases all : ∀ z ∈ T, P z
  · have hx' := fun he : x = w => hw (he ▸ hx)
    have hy' := fun he : y = w => hw (he ▸ hy)
    have hp : SingleDelete (· ≠ w) := fun _ _ hn kn =>
      (not_not.mp hn).trans (not_not.mp kn).symm
    apply pull_walk (h _ hp hx' hy')
    intro a b e na nb
    obtain ⟨ha,hb'⟩ := thin_inside e
    exact .single ⟨all _ ha,all _ hb',.inl (hb.direct e na nb)⟩
  push Not at all
  obtain ⟨z,hz,hd⟩ := all
  exact pull_walk (h _ hs px py) (fun _ _ e => thin_survive e hs hz hd)

lemma Barrier.slim [Fintype V] (hb : Barrier g T w) (hw : ¬ Hybrid (thin g T) w) :
    Slimmer (thin g T) g :=
  charge (hb.no_growth hw) (fun _ _ => hb.preserve hw)

end Proof

end AnchoredHybridsDraft
