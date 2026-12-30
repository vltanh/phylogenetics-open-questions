module

public import FullTreeClosure.Vertices

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

namespace Canonical
open scoped Classical
noncomputable section

variable {X : Type*} [DecidableEq X] [Fintype X] {P : Profile X}

variable [Nonempty X] {u v : Point P} {p q : Label X}

lemma reach (h : (graph P).Reach u v) : u = v ∨ arc u v := by
  induction h with
  | refl => exact .inl rfl
  | tail _ e ih =>
    rcases ih with rfl|f
    · exact .inr e
    exact .inr (arc_chain f e)

lemma common : (graph P).Common p u ↔ p.val ⊆ cells u := by
  constructor
  · intro h x hx
    rcases reach (h x hx) with rfl|e
    · exact mem_singleton_self _
    exact arc_sub e (mem_singleton_self _)
  intro h x hx
  by_cases k : u = name P x
  · rw [k]
    exact .refl
  exact .single (arc_leaf (h hx) k)

lemma primary_reach (h : primary u) (k : cells u ⊆ cells v)
    (f : cells u = cells v → primary v) : (graph P).Reach v u := by
  by_cases e : cells u = cells v
  · rw [primary_eq h (f e) e]
  exact .single (.inr ⟨h,Finset.ssubset_iff_subset_ne.mpr ⟨k,e⟩⟩)

lemma lowest (hp : P.used p) : (graph P).Least p (mark hp) := by
  refine ⟨common.mpr (P.ends _ hp),?_⟩
  intro v h
  have k := common.mp h
  cases v with
  | inl s =>
    refine primary_reach trivial ?_ (fun _ => trivial)
    change P.span p ⊆ s.val
    change p.val ⊆ s.val at k
    rcases s.property with e|⟨q,hq,e⟩
    · rw [e]
      exact subset_univ _
    rw [e] at k ⊢
    exact P.closed _ _ hp hq k
  | inr d =>
    change p.val ⊆ d.1.val.val at k
    obtain ⟨x,rfl⟩ := singleton_label (pair_subset k (fun e => d.1.property (e ▸ hp)))
    refine primary_reach trivial ?_ ?_
    · change P.span (diagonal x) ⊆ _
      rw [P.fixed]
      exact k
    intro e
    change P.span (diagonal x) = d.1.val.val at e
    rw [P.fixed] at e
    exact (d.1.property ((show d.1.val = diagonal x from Subtype.ext e.symm).symm ▸ hp)).elim

lemma undefined_pair (h : (graph P).Least p u) : P.used p := by
  by_contra n
  let a (b : Bool) : Point P := .inr (⟨p,n⟩,b)
  have eq (b : Bool) : a b = u := by
    rcases reach (h.2 (a b) (common.mpr Subset.rfl)) with e|⟨e,_⟩|⟨_,f⟩
    · exact e
    · contradiction
    exact (f.2 (common.mp h.1)).elim
  have e := (eq false).trans (eq true).symm
  simp [a] at e

lemma full_eq (P : Profile X) : (graph P).full = P.rel := by
  funext p q
  apply propext
  constructor
  · rintro ⟨u,v,hu,hv,t⟩
    have hp := undefined_pair hu
    have hq := undefined_pair hv
    obtain rfl := least_unique hu (lowest hp)
    obtain rfl := least_unique hv (lowest hq)
    refine ⟨hp,hq,(common (u:=mark hq)).mp ?_⟩
    exact fun x hx => t.trans (hu.1 x hx)
  intro h
  exact ⟨_,_,lowest h.1,lowest h.2.1,(lowest h.1).2 _ (common.mpr h.2.2)⟩

end
end Canonical

end FullTreeClosureDraft.Proof
