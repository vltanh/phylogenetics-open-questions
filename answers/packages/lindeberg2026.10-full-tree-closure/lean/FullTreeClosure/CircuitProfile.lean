module

public import FullTreeClosure.CircuitDefs
public import FullTreeClosure.Column

set_option autoImplicit false

@[expose] public section

namespace FullTreeClosureDraft.Proof
open Finset Relation

open Circuit
variable {N : Type*} [DecidableEq N] {D : Circuit N}
    {u v : N} {b : Bool} {p q : Label (Leaf N)}
    {A : Finset (Comparison (Leaf N))} {S : Finset N}

lemma pair_card (i : Option N) : (pair i).val.card = 2 := card_pair (by simp)

lemma pair_mem (i : Option N) (b : Bool) : (i,b) ∈ (pair i).val := by
  cases b <;> simp [pair]

lemma pair_point {i : Option N} {e : Leaf N} (h : e ∈ (pair i).val) : e.1 = i := by
  rcases mem_insert.mp h with rfl|h
  · rfl
  obtain rfl := mem_singleton.mp h
  rfl

lemma pair_tag (i : Option N) : tag (pair i) = i :=
  pair_point (Classical.choose_spec (card_pos.mp (pair i).property.1))

lemma diag_tag (e : Leaf N) : tag (diagonal e) = e.1 :=
  congrArg Prod.fst (mem_singleton.mp (Classical.choose_spec
    (card_pos.mp (diagonal e).property.1)))

lemma pair_inj {i j : Option N} (h : pair i = pair j) : i = j := by
  rw [←pair_tag i,←pair_tag j,h]

lemma active_pair (i : Option N) : active (pair i) := .inr ⟨i,rfl⟩

lemma active_cases (h : active p) : (∃ x, p = diagonal x) ∨ ∃ i, p = pair i :=
  h.imp singleton_label id

variable [Fintype N]

lemma mask_pair (D : Circuit N) (i : Option N) : D.mask (pair i) = D.layer i := by
  simp [mask,pair_card,pair_tag]

lemma mask_leaf (D : Circuit N) (x : Leaf N) : D.mask (diagonal x) = {x} := by
  simp [mask,diagonal]

lemma layer_mem : (some v,b) ∈ D.layer (some u) ↔ v = u ∨ D.pred v b = u := by
  simp [layer]

lemma layer_excludes (D : Circuit N) (u : N) (b : Bool) : (none,b) ∉ D.layer (some u) := by
  simp [layer]

lemma lay_included (D : Circuit N) (i : Option N) : (pair i).val ⊆ D.layer i := by
  cases i with
  | none => exact subset_univ _
  | some v =>
    intro e he
    obtain ⟨i,b⟩ := e
    obtain rfl : i = some v := pair_point he
    exact layer_mem.mpr (.inl rfl)

lemma unique_layer {i : Option N} (h : (pair i).val ⊆ D.layer (some u)) : i = some u := by
  cases i with
  | none => exact (layer_excludes D u false (h (pair_mem _ _))).elim
  | some v =>
    by_cases he : v = u
    · exact congrArg some he
    have a := (layer_mem.mp (h (pair_mem _ false))).resolve_left he
    have b := (layer_mem.mp (h (pair_mem _ true))).resolve_left he
    exact (D.split v (a.trans b.symm)).elim

lemma mask_contains (D : Circuit N) (h : active p) : p.val ⊆ D.mask p := by
  rcases active_cases h with ⟨x,rfl⟩|⟨i,rfl⟩
  · rw [mask_leaf]
    exact Subset.rfl
  rw [mask_pair]
  exact lay_included _ _

lemma mask_closed (hp : active p) (hq : active q) (h : p.val ⊆ D.mask q) :
    D.mask p ⊆ D.mask q := by
  rcases active_cases hp with ⟨x,rfl⟩|⟨i,rfl⟩
  · rw [mask_leaf]
    exact h
  rcases active_cases hq with ⟨y,rfl⟩|⟨j,rfl⟩
  · rw [mask_leaf] at h
    have k := card_le_card h
    rw [pair_card,card_singleton] at k
    omega
  rw [mask_pair] at h
  cases j with
  | none => rw [mask_pair D none];exact subset_univ _
  | some u =>
    rw [unique_layer h]

noncomputable def circuitProfile (D : Circuit N) : Profile (Leaf N) where
  used := active
  span := D.mask
  leaves _ := .inl (card_singleton _)
  fixed := mask_leaf D
  ends _ := mask_contains D
  closed _ _ := mask_closed

end FullTreeClosureDraft.Proof
