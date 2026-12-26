module
public import OrderlySplits.Pair
@[expose] public noncomputable section
namespace OrderlySplits
open scoped Classical
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {F : System α} {A B C D S T U : Finset α} {x y z : α}

theorem corners_of_missing (o : Closed F) (p : partition4 A B C D)
    (s : hasSide F (A ∪ B)) (t : hasSide F (A ∪ C)) (n : ¬hasSide F (B ∪ C)) :
    hasSide F A ∧ hasSide F B ∧ hasSide F C ∧ hasSide F D := by
  have a {X Y Z W : Finset α} (h : partition4 X Y Z W)
      (i : hasSide F (X ∪ Y)) (j : hasSide F (X ∪ Z)) (k : ¬hasSide F (X ∪ W)) :
      hasSide F X := by
    by_contra f
    exact k (o h i j f).1
  have u : ¬hasSide F (A ∪ D) := by
    intro l
    have := l.other
    rw [part_compl (part_swap (part_turn p))] at this
    exact n this
  have v := s.other
  have w := t.other
  rw [part_compl p] at v
  rw [part_compl (part_swap p)] at w
  exact ⟨a p s t u,a (part_flip p) (by rwa [union_comm]) w n,
    a (part_flip (part_swap p)) (by rwa [union_comm]) v (by rwa [union_comm]),
    a (part_back p) (by rwa [union_comm]) (by rwa [union_comm]) (by rwa [union_comm])⟩

theorem swap_equal (b : basis F) (o : Closed F) (p : partition4 {x} {y} B C)
    (r : pairings F {x} {y} B) : B.card = C.card := by
  have h {V W : Finset α} (i : partition4 {x} {y} V W)
      (j : pairings F {x} {y} V) : W.card ≤ V.card := by
    by_cases f : V.card ≤ W.card
    · simpa only [card_singleton,one_mul] using product_core F b.1 b.2.1 o _ _ _ _ i j
        (by simp) (by rw [card_singleton];exact card_pos.mpr i.2.2.1) f
    omega
  have a := r.2.1.other
  have c := r.2.2.other
  rw [part_compl (part_swap p)] at a
  rw [part_compl (part_swap (part_flip (part_turn p)))] at c
  exact (h (part_turn p) ⟨r.1,c,a⟩).antisymm (h p r)

theorem tip_info (p : partition4 {x} {y} B C) (z : α) :
    (z = x ∧ z ≠ y ∧ z ∉ B ∧ z ∉ C) ∨ (z ≠ x ∧ z = y ∧ z ∉ B ∧ z ∉ C) ∨
    (z ≠ x ∧ z ≠ y ∧ z ∈ B ∧ z ∉ C) ∨ (z ≠ x ∧ z ≠ y ∧ z ∉ B ∧ z ∈ C) := by
  simpa only [mem_singleton] using parts p z

theorem swap_strip (b : basis F) (o : Closed F) (p : partition4 {x} {y} B C)
    (r : pairings F {x} {y} B) (sub : A ⊆ B) (a : 0 < A.card) (l : A.card < B.card)
    (t : hasSide F ({x} ∪ A)) : False := by
  have e := swap_equal b o p r
  have ne : (B \ A).Nonempty := sdiff_nonempty.mpr (fun h => l.not_ge (card_le_card h))
  have size : (B \ A ∪ C).card = (B \ A).card + C.card := by
    apply card_union_of_disjoint
    exact Disjoint.mono_left sdiff_subset p.2.2.2.2.2.2.2.2.2.2
  have u : partition4 {x} {y} A (B \ A ∪ C) := by
    refine ⟨by simp,by simp,card_pos.mp a,ne.mono subset_union_left,?_,?_,?_,?_,?_,?_,?_⟩
    · ext z;have := tip_info p z;have := @sub z
      simp only [mem_union,mem_singleton,mem_sdiff,mem_univ];grind
    all_goals
      rw [disjoint_left];intro z;have := tip_info p z;have := @sub z
      simp only [mem_union,mem_singleton,mem_sdiff];grind
  have h : hasSide F (B \ A ∪ C) := by
    have i := r.1.other
    have j := t.other
    rw [part_compl u,union_comm] at i
    rw [part_compl (part_swap u),union_comm] at j
    exact o.heavy (part_back u) i j (by simp only [size,card_singleton,mul_one];omega)
  have v : partition4 ({y} ∪ A) (B \ A) {x} C := by
    refine ⟨by simp,ne,by simp,p.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
    · ext z;have := tip_info p z;have := @sub z
      simp only [mem_union,mem_singleton,mem_sdiff,mem_univ];grind
    all_goals
      rw [disjoint_left];intro z;have := tip_info p z;have := @sub z
      simp only [mem_union,mem_singleton,mem_sdiff];grind
  have q : hasSide F ({y} ∪ A) := by
    apply o.heavy v
    · rw [union_assoc,union_sdiff_of_subset sub];exact r.2.2
    · have := h.other
      rw [← part_compl (part_swap v),compl_compl] at this
      exact this
    have w := card_le_card (show B \ A ⊆ B from sdiff_subset)
    have j := card_inter_add_card_sdiff B A
    rw [inter_eq_right.mpr sub] at j
    have f : 1 ≤ ({y} ∪ A).card := card_pos.mpr (by simp)
    rw [card_singleton,mul_one]
    exact lt_of_lt_of_le (show (B \ A).card < C.card by omega)
      (by simpa using Nat.mul_le_mul_right C.card f)
  have := swap_equal b o u ⟨r.1,t,q⟩
  omega

end OrderlySplits
