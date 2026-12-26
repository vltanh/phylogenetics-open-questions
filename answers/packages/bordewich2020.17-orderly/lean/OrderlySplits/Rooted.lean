module
public import OrderlySplits.Grid
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

variable {X Q : Finset α}

theorem cornerClosed.combine (h : cornerClosed F) (s : hasSide F S) (t : hasSide F T)
    (i : (S ∩ T).Nonempty) (k : ¬S ⊆ T) (l : ¬T ⊆ S) (a : S ⊆ X) (b : T ⊆ X)
    (p : X ≠ univ) :
    hasSide F (S ∩ T) ∧ hasSide F (S \ T) ∧ hasSide F (S ∪ T) := by
  have g : Cross S T := by
    obtain ⟨z,_,hz⟩ := not_subset.mp (show ¬univ ⊆ X from fun h => p (Subset.antisymm (subset_univ _) h))
    refine ⟨card_pos.mpr i,?_,?_,card_pos.mpr ⟨z,mem_inter.mpr
      ⟨mem_compl.mpr (mt (@a z) hz),mem_compl.mpr (mt (@b z) hz)⟩⟩⟩
    · rw [← sdiff_eq_inter_compl,card_pos];exact sdiff_nonempty.mpr k
    rw [inter_comm,← sdiff_eq_inter_compl,card_pos];exact sdiff_nonempty.mpr l
  obtain ⟨c,d,_,e⟩ := h _ _ _ _ g.grid (by rwa [grid_row]) (by rwa [grid_col])
  rw [sdiff_eq_inter_compl]
  exact ⟨c,d,by simpa using e.other⟩

structure Block (F : System α) (X Q : Finset α) : Prop where
  proper : X ≠ univ
  side : hasSide F Q
  nonempty : Q.Nonempty
  inside : Q ⊂ X
  maximal : ∀ ⦃S⦄, hasSide F S → Q ⊆ S → S ⊂ X → S = Q

def Row (F : System α) (X Q S : Finset α) :=
  S ⊆ X ∧ X \ Q ⊆ S ∧ (hasSide F S ∨ S = X \ Q)

theorem Block.proj (b : Block F X Q) (h : cornerClosed F)
    (s : hasSide F S) (j : S ⊆ X) (k : X \ Q ⊆ S) :
    hasSide F (S ∩ Q) ∨ S ∩ Q = ∅ := by
  by_cases n : Q ⊆ S
  · rw [inter_eq_right.mpr n];exact Or.inl b.side
  by_cases e : (S ∩ Q).Nonempty
  · have l : ¬S ⊆ Q := by
      obtain ⟨u,i⟩ := sdiff_nonempty.mpr (ssubset_def.mp b.inside).2
      exact fun g => (mem_sdiff.mp i).2 (g (k i))
    exact Or.inl (h.combine s b.side e l n j (ssubset_def.mp b.inside).1 b.proper).1
  exact Or.inr (not_nonempty_iff_eq_empty.mp e)

theorem Block.classify (b : Block F X Q) (h : cornerClosed F) (s : hasSide F S)
    (j : S ⊆ X) : S ⊆ Q ∨ S ⊆ X \ Q ∨ Row F X Q S := by
  by_cases k : S ⊆ Q
  · exact Or.inl k
  by_cases n : Q ⊆ S
  · have l : X ⊆ S := by
      by_contra r
      exact k (b.maximal s n (ssubset_def.mpr ⟨j,r⟩)).subset
    exact Or.inr (Or.inr ⟨j,sdiff_subset.trans l,Or.inl s⟩)
  by_cases e : (S ∩ Q).Nonempty
  · have m := (ssubset_def.mp b.inside).1
    have t := (h.combine s b.side e k n j m b.proper).2.2
    have f : X ⊆ S ∪ Q := by
      by_contra r
      have := b.maximal t subset_union_right (ssubset_def.mpr ⟨union_subset j m,r⟩)
      exact k (subset_union_left.trans this.subset)
    refine Or.inr (Or.inr ⟨j,?_,Or.inl s⟩)
    intro z l
    exact (mem_union.mp (f (mem_sdiff.mp l).1)).resolve_right (mem_sdiff.mp l).2
  right;left
  intro z l
  exact mem_sdiff.mpr ⟨j l,fun v => e ⟨z,mem_inter.mpr ⟨l,v⟩⟩⟩

end OrderlySplits
