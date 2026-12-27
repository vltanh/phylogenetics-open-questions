module
public import SplitDiversity.Quartet
@[expose] public noncomputable section
open scoped Classical
namespace SplitDiversity
open Finset
variable {α : Type} [DecidableEq α] {X Q A : Finset α} {R : Finset (Finset α)}
  {a b c d : α}

omit [DecidableEq α] in
theorem parts_different {v x y z : α} (h : Separates R v x y z) :
    v ≠ y ∧ v ≠ z ∧ x ≠ y ∧ x ≠ z := by
  obtain ⟨_,_,g⟩ := h
  grind

theorem forbidden (w : Weak X R) (ma : a ∈ X) (mb : b ∈ X) (mc : c ∈ X) (md : d ∈ X)
    (p : Separates R a b c d) (q : Separates R a c b d) (r : Separates R a d b c) : False := by
  obtain ⟨ac,ad,bc,bd⟩ := parts_different p
  obtain ⟨ab,_,_,cd⟩ := parts_different q
  let Q := ({a,b,c,d} : Finset α)
  have card : Q.card = 4 := card_eq_four.mpr ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩
  have le : (cuts R Q).card ≤ 2 := w Q (by simp [Q,insert_subset_iff,ma,mb,mc,md]) card
  have A : groupCut Q a b ∈ cuts R Q := (observes rfl ab ac ad bc bd cd).mpr p
  have B : groupCut Q a c ∈ cuts R Q :=
    (observes (by unfold Q;rw [insert_comm b c]) ac ab ad bc.symm cd bd).mpr q
  have C : groupCut Q a d ∈ cuts R Q := (observes
    (by ext;simp [Q];tauto) ad ab ac bd.symm cd.symm bc).mpr r
  exact le.not_gt (two_lt_card.mpr ⟨_,A,_,B,_,C,(cut_inj Q a).ne bc,(cut_inj Q a).ne bd,
    (cut_inj Q a).ne cd⟩)

theorem triple_of_failure (w : ¬Weak X R) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X,
    Separates R a b c d ∧ Separates R a c b d ∧ Separates R a d b c := by
  unfold Weak at w
  push Not at w
  obtain ⟨Q,sub,card,lt⟩ := w
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,e⟩ := card_eq_four.mp card
  have ma : a ∈ Q := by simp [e]
  have mb : b ∈ Q := by simp [e]
  have mc : c ∈ Q := by simp [e]
  have md : d ∈ Q := by simp [e]
  have eq : cuts R Q = (Q.erase a).image (groupCut Q a) := by
    apply eq_of_subset_of_card_le (classify card ma)
    apply card_image_le.trans
    rw [card_erase_of_mem ma,card]
    exact lt
  have keep (v) (m : v ∈ Q) (ne : a ≠ v) : groupCut Q a v ∈ cuts R Q := by
    rw [eq]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨ne.symm,m⟩)
  exact ⟨a,sub ma,b,sub mb,c,sub mc,d,sub md,
    (observes e ab ac ad bc bd cd).mp (keep b mb ab),
    (observes (by rw [e,insert_comm b c]) ac ab ad bc.symm cd bd).mp (keep c mc ac),
    (observes (by ext;simp [e];tauto) ad ab ac bd.symm cd.symm bc).mp (keep d md ad)⟩

end SplitDiversity
