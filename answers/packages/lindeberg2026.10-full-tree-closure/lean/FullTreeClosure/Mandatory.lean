module

public import FullTreeClosure.CircuitProfile

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open Circuit
variable {N : Type*} [DecidableEq N] {D : Circuit N}
    {u v : N} {b : Bool} {p q : Label (Leaf N)}
    {A : Finset (Comparison (Leaf N))} {S : Finset N}

variable [Fintype N]

omit [Fintype N] in
lemma outgoing_notin (D : Circuit N) (v : N) (b : Bool) :
    (some v,b) ∉ (pair (some (D.pred v b))).val := by
  intro h
  exact D.irref _ _ (Option.some.inj (pair_point h)).symm

lemma lower_edge (h : Same D.order A) (v : N) (b : Bool) :
    Raw A (diagonal (some v,b)) (pair (some (D.pred v b))) := by
  by_contra hn
  let u := D.pred v b
  let x : Leaf N := (some v,b)
  let q := pair (some u)
  have hw : D.mask q = D.layer (some u) := mask_pair _ _
  have drop : q.val ⊆ (D.layer (some u)).erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl;exact outgoing_notin D v b hy,lay_included _ _ hy⟩
  have incoming (p : Label (Leaf N)) (g : Raw A p q) : p.val ⊆ (D.layer (some u)).erase x := by
    obtain ⟨hp,_,k⟩ := same_restricted h _ _ g
    rw [hw] at k
    rcases active_cases hp with ⟨y,rfl⟩|⟨i,rfl⟩
    · have ne : y ≠ x := by rintro rfl; exact hn g
      exact singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,k (mem_singleton_self y)⟩)
    rw [unique_layer k]
    exact drop
  have closed (p : Label (Leaf N)) (hp : active p) (he : p ≠ q)
      (k : p.val ⊆ (D.layer (some u)).erase x) : D.mask p ⊆ (D.layer (some u)).erase x := by
    rcases active_cases hp with ⟨y,rfl⟩|⟨i,rfl⟩
    · rw [mask_leaf]
      exact k
    exact (he (congrArg pair (unique_layer (k.trans (erase_subset _ _))))).elim
  have impossible : D.mask q ⊆ (D.layer (some u)).erase x :=
    column_bound (circuitProfile D) A q _ h (active_pair _) drop incoming closed
  rw [hw] at impossible
  exact notMem_erase _ _ (impossible (layer_mem.mpr (.inr rfl)))

lemma mandatory_member :
    (p,q) ∈ D.mandatory ↔ ∃ v b, p = diagonal (some v,b) ∧ q = pair (some (D.pred v b)) := by
  constructor
  · intro h
    obtain ⟨⟨v,b⟩,_,k⟩ := mem_image.mp h
    exact ⟨v,b,(congrArg Prod.fst k).symm,(congrArg Prod.snd k).symm⟩
  rintro ⟨v,b,rfl,rfl⟩
  exact mem_image.mpr ⟨(v,b),mem_univ _,rfl⟩

lemma mandatory_card (D : Circuit N) : D.mandatory.card = 2 * Fintype.card N := by
  unfold mandatory
  rw [card_image_of_injective,card_univ,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm]
  intro e f he
  have k := congrArg (fun a : Comparison (Leaf N) => a.1.val) he
  simpa [diagonal,Prod.ext_iff] using k

/-- `lem:mandatory` Every outgoing port forces a separate singleton comparison. -/
theorem forced_comparisons (D : Circuit N) (A : Finset (Comparison (Leaf N)))
    (h : Same D.order A) : D.mandatory ⊆ A ∧ D.mandatory.card = 2 * Fintype.card N := by
  refine ⟨?_,mandatory_card _⟩
  rintro ⟨p,q⟩ g
  obtain ⟨v,b,rfl,rfl⟩ := mandatory_member.mp g
  exact lower_edge h v b

end FullTreeClosureDraft.Proof
