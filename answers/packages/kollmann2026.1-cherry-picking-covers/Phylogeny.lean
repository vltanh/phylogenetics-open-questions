import CoverAlgorithm

namespace CherryPickingCovers
open Finset

/-- Rooted trees in the clade representation: vertices are the members of a
laminar family, joined to their maximal proper subclades. Unary vertices
disappear when equal descendant sets are identified. -/
def Laminar (H : Hierarchy) := ∀ A∈H,∀ B∈H,A⊆B ∨ B⊆A ∨ Disjoint A B

def restricted (H : Hierarchy) (D : Taxa) := insert D ((H.image (·∩D)) ∪ D.image singleton)

theorem restricted_laminar {H} (lam:Laminar H) (D : Taxa) : Laminar (restricted H D) := by
  have all (X) (m:X∈restricted H D) : X⊆D := by
    rcases mem_insert.mp m with rfl|m
    · exact Subset.rfl
    rcases mem_union.mp m with m|m
    · obtain ⟨_,_,rfl⟩:=mem_image.mp m;exact inter_subset_right
    · obtain ⟨_,h,rfl⟩:=mem_image.mp m;exact singleton_subset_iff.mpr h
  have one (i) (S:Taxa) : {i}⊆S ∨ Disjoint {i} S := by
    by_cases a:i∈S
    · exact Or.inl (singleton_subset_iff.mpr a)
    · exact Or.inr (disjoint_left.mpr fun _ h inS=>a (mem_singleton.mp h ▸ inS))
  intro A am B bm
  rcases mem_insert.mp am with rfl|am
  · exact Or.inr (Or.inl (all _ bm))
  rcases mem_insert.mp bm with rfl|bm
  · exact Or.inl (all _ (mem_insert_of_mem am))
  rcases mem_union.mp am with am|am
  · obtain ⟨S,sm,rfl⟩:=mem_image.mp am
    rcases mem_union.mp bm with bm|bm
    · obtain ⟨T,tm,rfl⟩:=mem_image.mp bm
      rcases lam _ sm _ tm with sub|sub|ds
      · exact Or.inl (inter_subset_inter_right sub)
      · exact Or.inr (Or.inl (inter_subset_inter_right sub))
      · exact Or.inr (Or.inr (ds.mono inter_subset_left inter_subset_left))
    · obtain ⟨i,_,rfl⟩:=mem_image.mp bm
      rcases one i (S∩D) with a|b
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr b.symm)
  · obtain ⟨i,_,rfl⟩:=mem_image.mp am
    rcases one i B with a|b
    · exact Or.inl a
    · exact Or.inr (Or.inr b)

def Parent (H : Hierarchy) (x : ℕ) (C : Taxa) :=
  C∈H ∧ x∈C ∧ 2≤C.card ∧ ∀ B∈H,x∈B → 2≤B.card → C⊆B

private theorem ancestor_agree {H D x y} (mx:x∈D) (my:y∈D) (ne:x≠y) :
    Cherry H D x y ↔ ∀ C∈restricted H D,2≤C.card → (x∈C ↔ y∈C) := by
  constructor
  · intro ch C cm large
    rcases mem_insert.mp cm with rfl|h
    · exact iff_of_true mx my
    rcases mem_union.mp h with h|h
    · obtain ⟨B,bm,rfl⟩:=mem_image.mp h
      simp only [mem_inter,mx,my,and_true]
      by_contra nope;have l:=ch.2.2.2 _ bm nope;omega
    · obtain ⟨i,_,rfl⟩:=mem_image.mp h;simp at large
  · intro all
    refine ⟨mx,my,ne,?_⟩
    intro B bm sep
    by_contra! two
    have a:=all (B∩D) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ bm))) two
    exact sep (by simpa only [mem_inter,mx,my,and_true] using a)

theorem parent_exists {F : Hierarchy} (lam:Laminar F) {D : Taxa} (root:D∈F) (many:2≤D.card) {x} (xD:x∈D) :
    ∃ C,Parent F x C := by
  let P:=F.filter fun C=>x∈C ∧ 2≤C.card
  obtain ⟨C,m,least⟩:=exists_min_image P Finset.card ⟨D,mem_filter.mpr ⟨root,xD,many⟩⟩
  obtain ⟨c,xc,big⟩:=mem_filter.mp m
  refine ⟨C,c,xc,big,?_⟩
  intro B bm xb nb
  rcases lam C c B bm with sub|rev|dis
  · exact sub
  · exact (eq_of_subset_of_card_le rev (least B (mem_filter.mpr ⟨bm,xb,nb⟩))).ge
  · exact False.elim (disjoint_left.mp dis xc xb)

/-- On the displayed restriction, the operational eligibility test says exactly
that two different leaves have the same parent in the clade inclusion tree. -/
theorem cherry_iff_common_parent {H D x y} (lam:Laminar H) (mx:x∈D) (my:y∈D) (ne:x≠y) :
    Cherry H D x y ↔ ∃ C,Parent (restricted H D) x C ∧ Parent (restricted H D) y C := by
  rw [ancestor_agree mx my ne]
  constructor
  · intro all
    have big:=one_lt_card.mpr ⟨_,mx,_,my,ne⟩
    obtain ⟨C,cm,xc,bg,inc⟩:=parent_exists (restricted_laminar lam D) (mem_insert_self D _) big mx
    exact ⟨C,⟨cm,xc,bg,inc⟩,cm,(all _ cm bg).mp xc,bg,
      fun B hm yb hb=>inc _ hm ((all _ hm hb).mpr yb) hb⟩
  · rintro ⟨C,pc,qc⟩ B bm nh
    exact ⟨fun xb=>pc.2.2.2 _ bm xb nh qc.2.1,fun yb=>qc.2.2.2 _ bm yb nh pc.2.1⟩

theorem cherry_exists {H} (lam:Laminar H) {D : Taxa} (many:2≤D.card) :
    ∃ x y,Cherry H D x y := by
  let F:=restricted H D
  let P:=F.filter fun C=>2≤C.card
  have lm:=restricted_laminar lam D
  obtain ⟨C,m,minimal⟩:=exists_min_image P Finset.card ⟨D,mem_filter.mpr ⟨mem_insert_self ..,many⟩⟩
  obtain ⟨cm,large⟩:=mem_filter.mp m
  obtain ⟨x,xc,y,yc,ne⟩:=one_lt_card.mp large
  have sub : C⊆D := by
    rcases mem_insert.mp cm with rfl|h
    · exact Subset.rfl
    rcases mem_union.mp h with h|h
    · obtain ⟨_,_,rfl⟩:=mem_image.mp h;exact inter_subset_right
    · obtain ⟨z,hz,rfl⟩:=mem_image.mp h;exact singleton_subset_iff.mpr hz
  have parent (i) (ci:i∈C) : Parent F i C := by
    refine ⟨cm,ci,large,?_⟩
    intro B bm ib nb
    rcases lm C cm B bm with lt|gt|dis
    · exact lt
    · exact (eq_of_subset_of_card_le gt (minimal B (mem_filter.mpr ⟨bm,nb⟩))).ge
    · exact False.elim (disjoint_left.mp dis ci ib)
  exact ⟨x,y,(cherry_iff_common_parent lam (sub xc) (sub yc) ne).mpr ⟨C,parent _ xc,parent _ yc⟩⟩

theorem valid_exists (H : Hierarchy) (lam:Laminar H) (D : Taxa) (ne:D.Nonempty) : ∃ s,Valid H D s := by
  induction n:D.card using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases one:D.card=1
    · exact ⟨[],.stop one⟩
    have nn:=card_pos.mpr ne
    obtain ⟨x,y,ch⟩:=cherry_exists lam (by omega : 2≤D.card)
    have de:=card_erase_of_mem ch.1
    obtain ⟨s,tail⟩:=ih (D.erase x).card (by omega) _ ⟨y,mem_erase.mpr ⟨ch.2.2.1.symm,ch.2.1⟩⟩ rfl
    exact ⟨_,.pick ch tail⟩

theorem phylogeny_cover (H : Hierarchy) (D : Taxa) (lam:Laminar H) (ne:D.Nonempty) (P : Finset Taxa) (k : ℕ) :
    coverTest H D k P=true ↔ Cover H D P k := coverTest_iff H D P k ne (valid_exists H lam D ne)

end CherryPickingCovers
