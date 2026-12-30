module

public import RootedEdgeSupport.Packing

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A]

lemma collapse {G H : Graph A} (h : G ⊆ H) : unsigned G ⊆ unsigned H := by
  intro t ht
  exact in_pack.mpr (lt_of_lt_of_le (in_pack.mp ht)
    (card_le_card (filter_subset_filter _ h)))

lemma unsigned_card (G : Graph A) : (unsigned G).card = G.card :=
  (pack_valid G undirect).2

lemma unsigned_copies (G : Graph A) (p : Renaming) (l : Link A) :
    copies (names p G) undirect (rename p l) = names p (copies G undirect l) := by
  ext e
  obtain ⟨t,rfl⟩ : ∃ t, token p t = e := by
    exact ⟨token p.symm e, by simp [token,rename_trans,rename_refl]⟩
  rw [mem_copies,mem_names,mem_names,mem_copies]
  have eq : undirect (token p t) = rename p (undirect t) := by
    exact congrArg Sum.inl (ends p t.1)
  rw [eq,(rename_inj p).eq_iff]

lemma unsigned_names (G : Graph A) (p : Renaming) :
    unsigned (names p G) = names p (unsigned G) := by
  ext e
  obtain ⟨t,rfl⟩ : ∃ t, token p t = e := by
    exact ⟨token p.symm e, by simp [token,rename_trans,rename_refl]⟩
  rw [mem_names,unsigned,unsigned,in_pack,in_pack]
  change t.2 < (copies (names p G) undirect (rename p t.1)).card ↔ _
  rw [unsigned_copies,names,card_image_of_injective _ (token_inj p)]

lemma diff_contracts (G H : Graph A) :
    (unsigned G \ unsigned H).card ≤ (G \ H).card := by
  have sub : unsigned (G ∩ H) ⊆ unsigned G ∩ unsigned H :=
    subset_inter (collapse inter_subset_left) (collapse inter_subset_right)
  have sm := card_le_card sub
  rw [unsigned_card] at sm
  have eq := card_sdiff_add_card_inter (unsigned G) (unsigned H)
  rw [unsigned_card] at eq
  have := card_sdiff_add_card_inter G H
  omega

theorem forgetting_contracts {A : Type u} [DecidableEq A] (G H : Graph A) :
    distance (topology (unsigned G)) (topology (unsigned H)) ≤
      distance (topology G) (topology H) := by
  obtain ⟨p,hp⟩ := (align_once G H).2
  rw [(align_once _ _).1,← hp]
  apply le_trans (upper _ _ p)
  rw [← unsigned_names]
  exact max_le_max (diff_contracts _ _) (diff_contracts _ _)

theorem shared_occurrences {A : Type u} [DecidableEq A] (G H : Graph A) (g : packed G)
    (h : packed H) :
    ∃ p : Renaming, (∀ q : Renaming, overlap (names q G) H Prod.fst Prod.fst ≤
      overlap (names p G) H Prod.fst Prod.fst) ∧
        distance (topology G) (topology H) + overlap (names p G) H Prod.fst Prod.fst =
          max G.card H.card := by
  have eq (p : Renaming) : overlap (names p G) H Prod.fst Prod.fst =
      (names p G ∩ H).card := by
    rw [← pack_overlap,repack ((preserve_slots G p).mpr g),repack h]
  simp_rw [eq]
  exact alignment_formula G H

end Net

end RootedEdgeSupport
