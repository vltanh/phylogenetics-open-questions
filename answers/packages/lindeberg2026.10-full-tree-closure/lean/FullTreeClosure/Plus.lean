module

public import FullTreeClosure.OrderDefs

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {p q r : Label X} {A : Finset (Comparison X)}
    {x : X} {P : Profile X}

omit [DecidableEq X] in
lemma has_point (p : Label X) : p.val.Nonempty := card_pos.mp p.property.1

lemma singleton_label (h : p.val.card = 1) : ∃ x, p = diagonal x := by
  obtain ⟨x,k⟩ := card_eq_one.mp h
  exact ⟨x,Subtype.ext k⟩

lemma small_label (h : p.val ⊆ {x}) : p = diagonal x := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le h
  rw [card_singleton]
  exact p.property.1

lemma raw_support (h : Raw A p q) : Supported A p ∧ Supported A q :=
  ⟨.inr (.inl ⟨q,h⟩),.inr (.inr ⟨p,h⟩)⟩

lemma diag_support (A : Finset (Comparison X)) (x : X) : Supported A (diagonal x) :=
  .inl (card_singleton _)

lemma plus_raw (h : Raw A p q) : Plus A p q := fun _ k => k.1 _ _ h

lemma plus_refl (h : Supported A p) : Plus A p p := fun _ k => k.2.2.1 _ h

lemma plus_step (h : Plus A p q) (k : Plus A q r) : Plus A p r :=
  fun _ t => t.2.1 _ _ _ (h _ t) (k _ t)

lemma plus_cross (h : Supported A p) (k : ∀ x ∈ p.val, Seen (Plus A) x q) : Plus A p q := by
  intro f hf
  apply hf.2.2.2 _ _ h
  intro y hy
  obtain ⟨s,g,hs⟩ := k y hy
  exact ⟨s,g f hf,hs⟩

lemma plus_support (h : Plus A p q) : Supported A p ∧ Supported A q := by
  apply h (fun a b => Supported A a ∧ Supported A b)
  refine ⟨fun _ _ => raw_support,fun _ _ _ s t => ⟨s.1,t.2⟩,fun _ s => ⟨s,s⟩,?_⟩
  intro a b s seen
  obtain ⟨y,hy⟩ := has_point a
  obtain ⟨r,g,_⟩ := seen y hy
  exact ⟨s,g.2⟩

lemma seen_push (h : Seen (Plus A) x p) (k : Plus A p q) : Seen (Plus A) x q := by
  obtain ⟨r,g,hx⟩ := h
  exact ⟨r,plus_step g k,hx⟩

lemma seen_self (h : Supported A p) (hx : x ∈ p.val) : Seen (Plus A) x p :=
  ⟨p,plus_refl h,hx⟩

lemma path_plus (hp : Supported A p) (h : ReflTransGen (Raw A) p q) : Plus A p q := by
  induction h with
  | refl => exact plus_refl hp
  | tail _ e ih => exact plus_step ih (plus_raw e)

lemma rel_self (hp : P.used p) : P.rel p p := ⟨hp,hp,P.ends _ hp⟩

lemma rel_sub (h : P.rel p q) : P.span p ⊆ P.span q :=
  P.closed _ _ h.1 h.2.1 h.2.2

lemma rel_trans (h : P.rel p q) (k : P.rel q r) : P.rel p r :=
  ⟨h.1,k.2.1,h.2.2.trans (rel_sub k)⟩

lemma supported_used (h : Restricted P.rel A) (hp : Supported A p) : P.used p := by
  rcases hp with k|⟨q,k⟩|⟨q,k⟩
  · obtain ⟨x,rfl⟩ := singleton_label k
    exact P.leaves x
  · exact (h _ _ k).1
  exact (h _ _ k).2.1

lemma plus_rel (h : Restricted P.rel A) (k : Plus A p q) : P.rel p q := by
  apply k P.rel
  refine ⟨h,fun _ _ _ => rel_trans,fun _ hp => rel_self (supported_used h hp),?_⟩
  intro a b s seen
  obtain ⟨x,hx⟩ := has_point a
  obtain ⟨_,g,_⟩ := seen x hx
  refine ⟨supported_used h s,g.2.1,?_⟩
  intro y hy
  obtain ⟨_,f,hm⟩ := seen y hy
  exact f.2.2 hm

lemma same_restricted {F : OrderOf X} (k : Same F A) : Restricted F A :=
  fun _ _ h => (k _ _).mp (plus_raw h)

lemma same_supported (h : Same P.rel A) (hp : P.used p) : Supported A p :=
  (plus_support ((h p p).mpr (rel_self hp))).1

/-- `lem:lower` The supplementary support and the predecessor masks characterize generation. -/
theorem masks_iff (P : Profile X) (A : Finset (Comparison X)) (hr : Restricted P.rel A) :
    Same P.rel A ↔ (∀ p, P.used p → Supported A p) ∧ FullMasks P A := by
  constructor
  · intro h
    refine ⟨fun _ => same_supported h,?_⟩
    intro q hq x hx
    exact ⟨diagonal x,(h _ _).mpr ⟨P.leaves _,hq,singleton_subset_iff.mpr hx⟩,
      mem_singleton_self _⟩
  rintro ⟨hs,hm⟩ p q
  exact ⟨plus_rel hr,fun k => plus_cross (hs _ k.1) fun _ hx => hm _ k.2.1 _ (k.2.2 hx)⟩

lemma path_order (h : Restricted P.rel A) (k : ReflTransGen (Raw A) p q) :
    P.span p ⊆ P.span q := by
  induction k with
  | refl => exact Subset.rfl
  | tail _ e ih => exact ih.trans (rel_sub (h _ _ e))

lemma strict_faithful (h : ∀ p q, Raw A p q → P.rel p q ∧ ¬ P.rel q p) :
    Faithful P.rel A := by
  intro p q g
  obtain ⟨r,s⟩ := h p q g
  exact ⟨r,fun k => plus_rel (P:=P) (fun _ _ e => (h _ _ e).1)
    (path_plus (raw_support g).2 k),fun k => (s k).elim⟩

end FullTreeClosureDraft.Proof
