module

public import EdgeMuConsensus.Signature

set_option autoImplicit false

@[expose] public section

namespace EdgeMuConsensusProof

open EdgeMuConsensusDraft
open Finset
open scoped Classical

variable {X : Type*} {O : Finset (Vec X)} {u v a b h g : Vec X}
  {p : Tag → Vec X → ℚ} {s t : Table X}

variable {s' t' : Table X} {x y z : Entry X}

lemma repr_id (O : Finset (Vec X)) (x : Entry X) : represents O x x := ⟨rfl,le_rfl⟩

lemma summary_id (O : Finset (Vec X)) (s : Table X) : summary O s s :=
  ⟨Subset.rfl,fun x hx => ⟨x,hx,repr_id O x⟩⟩

lemma summary_trans (a : summary O s t) (b : summary O t t') : summary O s t' := by
  refine ⟨b.1.trans a.1,fun w hw => ?_⟩
  obtain ⟨x,hx,⟨h1,h2⟩⟩ := a.2 w hw
  obtain ⟨y,hy,⟨h3,h4⟩⟩ := b.2 x hx
  exact ⟨y,hy,Eq.trans h1 h3,h4.trans h2⟩

lemma wins (s : Table X) (h : s.Nonempty) :
    winner s h ∈ s ∧ ∀ z ∈ s, (winner s h).2 ≤ z.2 :=
  Classical.choose_spec (s.exists_min_image Prod.snd h)

lemma pick_property (O : Finset (Vec X)) (s : Table X) (z : {x // x ∈ s})
    (hx : (fiber O s (signature O z.val.1)).Nonempty) :
    let w := winner (fiber O s (signature O z.val.1)) hx
    w ∈ s ∧ represents O z.val w := by
  obtain ⟨hw,hle⟩ := wins _ hx
  obtain ⟨hs,hk⟩ := mem_filter.mp hw
  exact ⟨hs, hk.symm, hle z.val (mem_filter.mpr ⟨z.property,rfl⟩)⟩

theorem thin_exact {X : Type*} (O : Finset (Vec X)) (s : Table X) :
    summary O s (thin O s) ∧
    ∀ x ∈ thin O s, ∀ y ∈ thin O s, agrees O x.1 y.1 → x = y := by
  have non (z : {x // x ∈ s}) : (fiber O s (signature O z.val.1)).Nonempty :=
    ⟨z.val, mem_filter.mpr ⟨z.property,rfl⟩⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (pick_property O s z (non z)).1
  · intro x hx
    let z : {v // v ∈ s} := ⟨x,hx⟩
    exact ⟨_, mem_image.mpr ⟨z, mem_attach _ _, rfl⟩, (pick_property O s z (non z)).2⟩
  · intro x hx y hy e
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    have h1 := (pick_property O s z (non z)).2.1
    have h2 := (pick_property O s w (non w)).2.1
    have ke : signature O z.val.1 = signature O w.val.1 := Eq.trans h1
      (Eq.trans e (same_symm h2))
    exact (show ∀ (a b : Set X × Option (Vec X)) (ea : (fiber O s a).Nonempty)
      (eb : (fiber O s b).Nonempty), a = b → winner _ ea = winner _ eb from by
        intro a b ea eb he
        cases he
        rfl) _ _ (non z) (non w) ke

lemma summary_union (a : summary O s t) (b : summary O s' t') :
    summary O (s ∪ s') (t ∪ t') := by
  refine ⟨union_subset_union a.1 b.1,fun x hx => ?_⟩
  rcases mem_union.mp hx with h1 | h2
  · obtain ⟨y,hy,e⟩ := a.2 x h1
    exact ⟨y,mem_union_left _ hy,e⟩
  · obtain ⟨y,hy,e⟩ := b.2 x h2
    exact ⟨y,mem_union_right _ hy,e⟩

lemma mem_combine {op : Entry X → Entry X → Entry X} :
    z ∈ combine h op s t ↔ ∃ x ∈ s, ∃ y ∈ t, compatible h x.1 y.1 ∧ op x y = z := by
  constructor
  · intro he
    obtain ⟨⟨x,y⟩,hx,e⟩ := mem_image.mp he
    obtain ⟨hs,ht⟩ := mem_filter.mp hx
    exact ⟨x,(mem_product.mp hs).1,y,(mem_product.mp hs).2,ht,e⟩
  · rintro ⟨x,hx,y,hy,hh,rfl⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hh⟩,rfl⟩

end EdgeMuConsensusProof
