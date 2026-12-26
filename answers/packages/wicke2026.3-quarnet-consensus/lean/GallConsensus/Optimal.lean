module

public import GallConsensus.ForestDefs

@[expose] public noncomputable section

namespace GallConsensus

open Finset

theorem move_decreases (s : Place) (B : GroupSet) (h : B ∈ moves s) :
    capacity (.cluster B) < capacity s ∧ capacity (follow s B) < capacity s := by
  cases s with
  | cluster S =>
    obtain ⟨hs,ht,hne⟩ := mem_filter.mp h
    have hb := mem_powerset.mp hs
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hb,hne⟩)
    have hx := ht.card_pos
    simp only [follow,capacity,card_sdiff_of_subset hb,Bool.toNat_true]
    omega
  | chain S H R b =>
    obtain ⟨hs,ht⟩ := mem_filter.mp h
    have hb := mem_powerset.mp hs
    have hlt := card_le_card hb
    simp only [follow,capacity,card_sdiff_of_subset hb]
    by_cases he : B = ∅
    · subst B
      simp at ht
      simp [ht]
    simp only [ite_eq_right he]
    have hx := card_pos.mpr (ne_empty_iff_nonempty.mp he)
    omega

theorem score_take (X : GroupSet) (C : Penalty) (s : Place) (B : GroupSet) (f r : Plan) :
    planScore X C s (.take B f r) = nodeScore X C s B +
      planScore X C (.cluster B) f + planScore X C (follow s B) r := by
  simp only [planScore,nodeScore,viewScore,views,List.map_append,List.sum_append,sum_add_distrib]

private theorem bounded (X : GroupSet) (C : Penalty) (n : ℕ) (s : Place) (t : Plan)
    (ht : Permitted s t) (hn : capacity s ≤ n) : optimum X C n s ≤ planScore X C s t := by
  induction n generalizing s t with
  | zero => simp [optimum]
  | succ n ih =>
    cases ht with
    | stop h => simp [optimum,h]
    | @take s B f r h hf hr =>
      obtain ⟨hl,hb⟩ := move_decreases s B h
      rw [optimum,dite_eq_left (show (moves s).Nonempty from ⟨B,h⟩),score_take]
      refine le_trans (inf'_le _ h) ?_
      exact Nat.add_le_add (Nat.add_le_add le_rfl (ih _ _ hf (by omega))) (ih _ _ hr (by omega))

theorem attain_piece (X : GroupSet) (C : Penalty) (n : ℕ) (s : Place)
    (hn : capacity s ≤ n) :
    ∃ t, Permitted s t ∧ planScore X C s t = optimum X C n s ∧
      ∀ u, Permitted s u → planScore X C s t ≤ planScore X C s u := by
  suffices ∃ t, Permitted s t ∧ planScore X C s t = optimum X C n s by
    obtain ⟨t,ht,he⟩ := this
    exact ⟨t,ht,he, fun u hu => he.le.trans (bounded X C n s u hu hn)⟩
  induction n generalizing s with
  | zero =>
    have hm : ¬(moves s).Nonempty := by
      rintro ⟨B,h⟩
      have := (move_decreases s B h).1
      omega
    exact ⟨.stop, .stop hm, by simp [optimum,planScore,viewScore,views]⟩
  | succ n ih =>
    by_cases hm : (moves s).Nonempty
    · obtain ⟨B,h,he⟩ := exists_mem_eq_inf' hm (fun B =>
        nodeScore X C s B + optimum X C n (.cluster B) + optimum X C n (follow s B))
      obtain ⟨hl,hb⟩ := move_decreases s B h
      obtain ⟨f,hf,he₁⟩ := ih (.cluster B) (by omega)
      obtain ⟨r,hr,he₂⟩ := ih (follow s B) (by omega)
      refine ⟨.take B f r, .take h hf hr, ?_⟩
      rw [score_take,he₁,he₂,optimum,dite_eq_left hm]
      exact he.symm
    exact ⟨.stop,.stop hm,by simp [optimum,hm,planScore,viewScore,views]⟩

theorem exact_consensus (X : GroupSet) (C : Penalty) (hx : X.Nonempty) :
    ∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧
      planScore X C (firstPlace X x) t = consensusValue X C hx ∧
      ∀ y ∈ X, ∀ u, Permitted (firstPlace X y) u →
        planScore X C (firstPlace X x) t ≤ planScore X C (firstPlace X y) u := by
  have hc (x : ℕ) : capacity (firstPlace X x) ≤ 3*X.card := by
    unfold firstPlace
    rw [capacity]
    exact Nat.mul_le_mul_left 3 (card_le_card (erase_subset _ _))
  obtain ⟨x,h,he⟩ := exists_mem_eq_inf' hx fun z => optimum X C (3*X.card) (firstPlace X z)
  obtain ⟨t,ht,he',_⟩ := attain_piece X C _ _ (hc x)
  have ha : planScore X C (firstPlace X x) t = consensusValue X C hx := he'.trans he.symm
  refine ⟨x,h,t,ht,ha,fun y hy u hu => ?_⟩
  rw [ha,consensusValue]
  exact (inf'_le _ hy).trans (bounded X C _ _ u hu (hc y))

end GallConsensus
