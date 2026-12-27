module

public import QfmExact.Glue

@[expose] public section

namespace QfmExact

open Finset

variable {t : Tree} {L R p : Rooted} {A B C D X : Side} {d : ℕ}

def treeQuartet (t : Tree) (W : Side) : Quartet :=
  ⟨W,(t.splits.image (fun edge => edge ∩ W)).filter (fun side => side.card = 2)⟩

def rename (A : Side) (d i : ℕ) := if i ∈ A then i else d

def renamed (A : Side) (d : ℕ) (q : Quartet) : Quartet :=
  ⟨q.support.image (rename A d), q.pairs.image (fun P => P.image (rename A d))⟩

theorem treePair (C : Side) (t : Tree) (W : Side) :
    C ∈ (treeQuartet t W).pairs ↔ (∃ B ∈ t.splits, B ∩ W = C) ∧ C.card = 2 := by
  simp [treeQuartet]

variable {W : Side}

private theorem pairAligned (ha : A ∈ t.splits) (hb : B ∈ t.splits) (hw : W.card = 4)
    (one : (W \ A).card ≤ 1) (two : (B ∩ W).card = 2) : Aligned t A B := by
  rcases Tree.compat hb ha with h|h|h|h
  · exact .inl h
  · have s : W ∩ A ⊆ B ∩ W := fun _ k =>
      mem_inter.mpr ⟨h (mem_inter.mp k).2,(mem_inter.mp k).1⟩
    have k := Finset.card_sdiff_add_card_inter W A
    have z := card_le_card s
    omega
  · have s : B ∩ W ⊆ W \ A := fun _ k =>
      mem_sdiff.mpr ⟨(mem_inter.mp k).2, (mem_sdiff.mp (h (mem_inter.mp k).1)).2⟩
    have k := card_le_card s
    omega
  · exact .inr h

theorem rename_inj (hd : d ∉ A) (one : (W \ A).card ≤ 1) :
    Set.InjOn (rename A d) W := by
  intro i hi j hj he
  change i ∈ W at hi
  change j ∈ W at hj
  by_cases h : i ∈ A
  · by_cases k : j ∈ A
    · simpa [rename,h,k] using he
    simp [rename,h,k] at he
    exact False.elim (hd (he ▸ h))
  by_cases k : j ∈ A
  · simp [rename,h,k] at he
    exact False.elim (hd (he.symm ▸ k))
  exact card_le_one.mp one i (mem_sdiff.mpr ⟨hi,h⟩) j (mem_sdiff.mpr ⟨hj,k⟩)

private theorem renamed_inter (_ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A)
    (_hb : B ∈ t.splits) (al : Aligned t A B) (hw : W ⊆ t.taxa) :
    (B ∩ W).image (rename A d) = (B ∩ insert d A) ∩ W.image (rename A d) := by
  have ht (i : ℕ) (hi : i ∈ W) : i ∈ B ↔ rename A d i ∈ B ∩ insert d A := by
    by_cases h : i ∈ A
    · simp [rename,h]
    have hi' := mem_sdiff.mpr (And.intro (hw hi) h)
    simp [rename,h]
    rcases al with s|s
    · exact iff_of_false (fun k => h (s k)) (fun k => (mem_sdiff.mp hd).2 (s k))
    · exact iff_of_true (s hi') (s hd)
  ext i
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨ka,kb⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨(ht j kb).mp ka,mem_image_of_mem _ kb⟩
  · intro h
    obtain ⟨ka,kb⟩ := mem_inter.mp h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp kb
    exact mem_image_of_mem _ (mem_inter.mpr ⟨(ht j hj).mpr ka,hj⟩)

theorem treeRename {u : Tree} (ha : A ∈ t.splits) (hd : d ∈ t.taxa \ A)
    (he : u.splits = projected (insert d A) t.splits) (hw : W ⊆ t.taxa)
    (four : W.card = 4) (one : (W \ A).card ≤ 1) :
    renamed A d (treeQuartet t W) = treeQuartet u (W.image (rename A d)) := by
  have hcard (B : Side) : ((B ∩ W).image (rename A d)).card = (B ∩ W).card :=
    card_image_of_injOn ((rename_inj (mem_sdiff.mp hd).2 one).mono (by
      intro i hi; exact (mem_inter.mp hi).2))
  suffices h : ((treeQuartet t W).pairs.image (fun C => C.image (rename A d))) =
      (treeQuartet u (W.image (rename A d))).pairs by
    simp only [renamed, show (treeQuartet t W).support = W from rfl,h]
    rfl
  ext C
  rw [mem_image,treePair,he]
  constructor
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨⟨B,hb,rfl⟩,two⟩ := (treePair _ _ _).mp hp
    have al := pairAligned ha hb four one two
    exact ⟨⟨_,alignedProjected ha hd hb al,(renamed_inter ha hd hb al hw).symm⟩,
      (hcard B).trans two⟩
  · rintro ⟨⟨K,hk,rfl⟩,two⟩
    obtain ⟨B,hb,al,rfl⟩ := alignedRepresentative ha hd hk
    have k := renamed_inter ha hd hb al hw
    rw [← k,hcard] at two
    exact ⟨_,(treePair _ _ _).mpr ⟨⟨B,hb,rfl⟩,two⟩,k⟩

end QfmExact
