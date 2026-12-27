module

public import FullTreeClosure.Plus

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

variable {X : Type*} [DecidableEq X] {p q r : Label X} {A : Finset (Comparison X)}
    {x : X} {P : Profile X}

/-- `lem:lower` A closed upper estimate on one column bounds its predecessor set. -/
theorem column_bound (P : Profile X) (A : Finset (Comparison X)) (q : Label X)
    (D : Finset X) (h : Same P.rel A) (hq : P.used q) (sub : q.val ⊆ D)
    (incoming : ∀ p, Raw A p q → p.val ⊆ D)
    (close : ∀ p, P.used p → p ≠ q → p.val ⊆ D → P.span p ⊆ D) :
    P.span q ⊆ D := by
  let f (p r : Label X) := P.rel p r ∧ (r = q → p.val ⊆ D)
  have hr := same_restricted h
  have k : Candidate A f := by
    refine ⟨?_,?_,?_,?_⟩
    · intro p r e
      exact ⟨hr _ _ e,by rintro rfl; exact incoming p e⟩
    · intro a b c g j
      refine ⟨rel_trans g.1 j.1,?_⟩
      intro he
      by_cases hb : b = q
      · exact g.2 hb
      exact g.1.2.2.trans (close b j.1.1 hb (j.2 he))
    · intro p hp
      exact ⟨rel_self (supported_used hr hp),by rintro rfl; exact sub⟩
    intro a b ha seen
    obtain ⟨x,hx⟩ := has_point a
    obtain ⟨_,g,_⟩ := seen x hx
    refine ⟨⟨supported_used hr ha,g.1.2.1,?_⟩,?_⟩
    · intro y hy
      obtain ⟨_,j,ey⟩ := seen y hy
      exact j.1.2.2 ey
    intro he y hy
    obtain ⟨_,j,ey⟩ := seen y hy
    exact j.2 he ey
  intro x hx
  have he : P.rel (diagonal x) q := ⟨P.leaves _,hq,singleton_subset_iff.mpr hx⟩
  exact (((h _ _).mpr he f k).2 rfl) (mem_singleton_self _)

omit [DecidableEq X] in
lemma pair_subset {a b : Label X} (k : a.val ⊆ b.val) (ne : a ≠ b) :
    a.val.card = 1 := by
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨k,mt Subtype.ext ne⟩)
  have := b.property.2
  have := a.property.1
  omega

lemma wide_incoming (h : Same P.rel A) (hq : P.used q)
    (wide : ¬ P.span q ⊆ q.val) : ∃ p, p ≠ q ∧ Raw A p q := by
  by_contra! hn
  apply wide
  refine column_bound P A q q.val h hq Subset.rfl ?_ ?_
  · intro p hp
    by_cases he : p = q
    · rw [he]
    exact (hn p he hp).elim
  intro p _ he hs
  obtain ⟨x,rfl⟩ := singleton_label (pair_subset hs he)
  rw [P.fixed]
  exact hs

lemma rel_eq {p q : Label X} (hp : P.used p) (hq : P.used q) :
    P.rel p q ↔ p.val ⊆ P.span q :=
  ⟨fun e => e.2.2,fun e => ⟨hp,hq,e⟩⟩

end FullTreeClosureDraft.Proof
