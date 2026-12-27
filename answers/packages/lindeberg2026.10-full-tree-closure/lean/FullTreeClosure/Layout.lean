module

public import FullTreeClosure.Column

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]

structure Layout (C : Finset (Finset X)) where
  span : Label X → Finset X
  sing : ∀ x : X, {x} ∈ C
  law : ∀ p, LeastCluster C p (span p)

variable {C : Finset (Finset X)} {p q : Label X} {A : Finset (Comparison X)}

omit [Fintype X] in
lemma least_eq {s t : Finset X} (h : LeastCluster C p s) (g : LeastCluster C p t) :
    s = t :=
  Subset.antisymm (h.2.2 _ g.1 g.2.1) (g.2.2 _ h.1 h.2.1)

namespace Layout
omit [Fintype X]

variable (L : Layout C)

def profile : Profile X where
  used _ := True
  span := L.span
  leaves _ := trivial
  fixed x := Subset.antisymm ((L.law _).2.2 _ (L.sing x) Subset.rfl) (L.law (diagonal x)).2.1
  ends p _ := (L.law p).2.1
  closed p q _ _ k := (L.law p).2.2 _ (L.law q).1 k

lemma full_eq : Full C = L.profile.rel := by
  funext a b
  apply propext
  constructor
  · rintro ⟨u,v,h,g,k⟩
    obtain rfl := least_eq h (L.law _)
    obtain rfl := least_eq g (L.law _)
    exact ⟨trivial,trivial,h.2.1.trans k⟩
  intro r
  exact ⟨_,_,L.law _,L.law _,rel_sub r⟩

lemma same_iff : SameClosure C A ↔ Same L.profile.rel A := by
  unfold SameClosure Same
  rw [L.full_eq]

lemma realizes_iff : Realizes C A ↔ Faithful L.profile.rel A := by
  unfold Realizes Faithful
  rw [L.full_eq]
  exact and_iff_right (fun _ _ => ⟨_,L.law _⟩)

lemma true_label (p : Label X) : L.profile.used p := trivial

lemma same (hr : Restricted L.profile.rel A) (hs : ∀ p, Supported A p)
    (hm : ∀ q, ∀ x ∈ L.span q, Seen (Plus A) x q) : Same L.profile.rel A :=
  (masks_iff _ _ hr).mpr ⟨fun _ _ => hs _,fun _ _ => hm _⟩

include L in
lemma incident (k : SameClosure C A) (p : Label X) : Supported A p :=
  same_supported (L.same_iff.mp k) (L.true_label p)

end Layout

omit [Fintype X] [DecidableEq X] in
lemma size_label (p : Label X) : p.val.card = 1 ∨ p.val.card = 2 := by
  have := p.property
  omega

omit [Fintype X] in
lemma support_pair (h : Supported A p) (hp : p.val.card = 2) :
    (∃ q, Raw A p q) ∨ ∃ q, Raw A q p := h.resolve_left (by omega)

def pairs (X : Type*) [Fintype X] [DecidableEq X] := univ.filter fun p : Label X => p.val.card = 2

lemma pairs_mem : p ∈ pairs X ↔ p.val.card = 2 := by simp [pairs]

lemma pair_cardinality (X : Type*) [Fintype X] [DecidableEq X] :
    (pairs X).card = (Fintype.card X).choose 2 := by
  have e : (pairs X).image Subtype.val = powersetCard 2 (univ : Finset X) := by
    ext s
    constructor
    · intro h
      obtain ⟨p,t,rfl⟩ := mem_image.mp h
      exact mem_powersetCard.mpr ⟨subset_univ _,pairs_mem.mp t⟩
    intro h
    have t := (mem_powersetCard.mp h).2
    exact mem_image.mpr ⟨⟨s,by omega⟩,pairs_mem.mpr t,rfl⟩
  rw [←card_image_of_injective _ Subtype.val_injective,e,card_powersetCard,card_univ]

omit [Fintype X] in
def edgeLabel (x y : X) : Label X :=
  ⟨{x,y},by
    by_cases h : x = y
    · simp [h]
    rw [card_pair h]
    exact ⟨by decide,le_rfl⟩⟩

omit [Fintype X] in
lemma edge_mem {x y z : X} : z ∈ (edgeLabel x y).val ↔ z = x ∨ z = y := by
  simp [edgeLabel]

omit [Fintype X] in
lemma edge_sub {x y : X} {s : Finset X} :
    (edgeLabel x y).val ⊆ s ↔ x ∈ s ∧ y ∈ s := by
  simp [edgeLabel,Finset.insert_subset_iff]

end FullTreeClosureDraft.Proof
