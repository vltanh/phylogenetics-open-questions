module

public import FullTreeClosure.Marks
public import FullTreeClosure.CircuitProfile

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

namespace Canonical
open scoped Classical
noncomputable section

variable {X : Type*} [DecidableEq X] [Fintype X] {P : Profile X}

variable [Nonempty X] {u v : Point P}

lemma middle (e : arc u v) : 2 ≤ (cells u).card := by
  have := card_pos.mpr (inhabited_cells u)
  by_contra! k
  obtain ⟨x,h⟩ := card_eq_one.mp (show (cells u).card = 1 by omega)
  exact no_descend e x (singleton_point h)

omit [Nonempty X] in
lemma represented (h : u ≠ top P) (k : primary u ∨ 2 < (cells u).card) :
    ∃ p, P.used p ∧ cells u = P.span p := by
  cases u with
  | inl a =>
    exact a.property.resolve_left (fun e => h (congrArg Sum.inl (Subtype.ext e)))
  | inr d =>
    exact ((k.resolve_left (fun e => e)).not_ge d.1.val.property.2).elim

omit [Nonempty X] in
lemma broad_primary (k : 2 < (cells u).card) : primary u := by
  cases u with
  | inl a => exact trivial
  | inr d => exact (k.not_ge d.1.val.property.2).elim

lemma short (h : Layered P) : (graph P).Shallow := by
  intro u v w z e f g
  have b := middle g
  have t := Or.resolve_left (show arc v w from f) (fun j => not_top e j.1)
  obtain ⟨p,hp,a⟩ := represented (not_top f) (.inl t.1)
  obtain ⟨q,hq,c⟩ := represented (not_top e) (.inr (b.trans_lt (card_lt_card t.2)))
  apply h p q hp hq (a ▸ b) _ (a ▸ c ▸ t.2)
  intro k
  exact not_top e (primary_eq (broad_primary (b.trans_lt (card_lt_card t.2))) trivial
    (c.trans k))

end
end Canonical

variable {X : Type*} [DecidableEq X] [Fintype X] {P : Profile X}

/-- `lem:semantic` A profile is an entire network order, including undefined pairs. -/
theorem profile_network [Nonempty X] (P : Profile X) : NetworkOrder P.rel := by
  classical
  exact ⟨_,inferInstance,Canonical.graph P,Canonical.rooted P,Canonical.branched P,
    Canonical.full_eq P⟩

/-- `lem:semantic` Incomparable proper nonsingleton spans permit a shallow network. -/
theorem profile_shallow [Nonempty X] (P : Profile X) (h : Layered P) :
    ShallowOrder P.rel := by
  classical
  exact ⟨_,inferInstance,Canonical.graph P,Canonical.rooted P,Canonical.branched P,
    Canonical.short h,Canonical.full_eq P⟩

open Circuit

variable {N : Type*} [DecidableEq N] [Fintype N]

lemma circuit_layered (D : Circuit N) : Layered (circuitProfile D) := by
  change ∀ p q, active p → active q → 2 ≤ (D.mask p).card → D.mask q ≠ univ →
    ¬ D.mask p ⊂ D.mask q
  intro p q hp hq b n t
  rcases active_cases hp with ⟨x,rfl⟩|⟨i,rfl⟩
  · simp [mask_leaf] at b
  rcases active_cases hq with ⟨x,rfl⟩|⟨_|v,rfl⟩
  · have k := b.trans_lt (card_lt_card t)
    simp [mask_leaf] at k
  · rw [mask_pair] at n
    exact n rfl
  have k := (mask_contains D hp).trans t.1
  rw [mask_pair] at k
  rw [unique_layer k] at t
  exact t.2 Subset.rfl

/-- `thm:circuit` The input relation has a witness of height at most two. -/
theorem circuit_shallow (D : Circuit N) : ShallowOrder D.order := by
  exact profile_shallow (circuitProfile D) (circuit_layered D)

end FullTreeClosureDraft.Proof
