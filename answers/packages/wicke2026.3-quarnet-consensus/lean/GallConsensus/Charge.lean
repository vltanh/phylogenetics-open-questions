module

public import GallConsensus.ForestDefs

@[expose] public noncomputable section

namespace GallConsensus

open Finset

variable {Q S H R B : GroupSet} {b : Bool}

lemma balance (Q : GroupSet) (h : B ⊆ R) :
    (Q ∩ (R \ B)).card + (Q ∩ B).card = (Q ∩ R).card := by
  rw [← inter_sdiff_assoc]
  have hx : (Q ∩ R) ∩ B = Q ∩ B := by
    rw [Finset.inter_assoc, inter_eq_right.mpr h]
  exact hx ▸ card_sdiff_add_card_inter (Q ∩ R) B

lemma chain_next (h : B ∈ moves (.chain S H R b)) :
    B ⊆ R ∧ (B = ∅ → b = true) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact ⟨mem_powerset.mp h₁, fun he => h₂.resolve_left (by simp [he])⟩

lemma coherent_next {s : Place} (hs : coherent s) (h : B ∈ moves s) :
    coherent (follow s B) := by
  cases s with
  | cluster S => exact ⟨mem_powerset.mp (mem_filter.mp h).1,Subset.rfl⟩
  | chain S H R b =>
    rw [coherent] at hs
    exact ⟨hs.1, Finset.Subset.trans sdiff_subset hs.2⟩

lemma budget (Q : GroupSet) (h : coherent (.chain S H R b)) :
    (Q ∩ H).card + (Q ∩ R).card ≤ (Q ∩ S).card := by
  rw [coherent] at h
  have hle : (Q ∩ R).card ≤ (Q ∩ (S \ H)).card :=
    card_le_card (inter_subset_inter Subset.rfl h.2)
  have := balance Q h.1
  omega

lemma spent (Q : GroupSet) (h : B ∈ moves (.chain S H R b)) :
    (hits Q S B).card + pending Q S (R \ B) (if B = ∅ then false else b) = pending Q S R b := by
  obtain ⟨hr,hb⟩ := chain_next h
  by_cases he : B = ∅
  · simp [pending,hits,he,hb he,add_comm]
  simp only [hits,pending,ite_eq_right he]
  have := balance Q hr
  omega

lemma count_limit (hq : Q.card = 4) (h : coherent (.chain S H R b)) :
    (Q ∩ H).card + pending Q S R b ≤ 4 := by
  have := budget Q h
  have := card_sdiff_add_card_inter Q S
  rw [pending]
  split <;> omega

theorem hybrid_owner (Q S H : GroupSet) (hq : Q.card = 4)
    (h : H ∈ moves (.cluster S)) :
    owner Q (.cluster S) H ↔ 3 ≤ (Q ∩ S).card ∧ (Q ∩ H).card = 2 := by
  have := balance Q (mem_powerset.mp (mem_filter.mp h).1)
  have := card_sdiff_add_card_inter Q S
  simp only [owner,eligible,follow,pending,ite_true]
  omega

theorem crossing_owner (Q S H R : GroupSet) (b : Bool) (B : GroupSet) (hq : Q.card = 4)
    (hs : coherent (.chain S H R b)) (h : B ∈ moves (.chain S H R b)) :
    owner Q (.chain S H R b) B ↔
      3 ≤ (Q ∩ S).card ∧ (Q ∩ H).card ≤ 1 ∧ (hits Q S B).card ≤ 2 ∧
      4 - ((Q ∩ H).card + pending Q S R b) < 2 ∧
      2 ≤ 4 - ((Q ∩ H).card + pending Q S R b) + (hits Q S B).card := by
  have hc := spent Q h
  have hp := Nat.sub_add_cancel (count_limit hq hs)
  have := card_sdiff_add_card_inter Q S
  simp only [owner,eligible,follow]
  by_cases he : B = ∅
  · have h₁ : (Q ∩ B).card = 0 := by simp [he]
    have h₂ : hits Q S B = Q \ S := by simp [hits,he]
    rw [h₂] at hc ⊢
    omega
  have h₂ : hits Q S B = Q ∩ B := by simp [hits,he]
  rw [h₂] at hc ⊢
  omega

lemma eligible_children (hq : Q.card = 4) {s : Place} (hs : coherent s) (h : B ∈ moves s) :
    (eligible Q (.cluster B) → eligible Q s ∧ ¬eligible Q (follow s B)) ∧
    (eligible Q (follow s B) → eligible Q s) := by
  cases s with
  | cluster S =>
    have := balance Q (mem_powerset.mp (mem_filter.mp h).1)
    simp only [eligible,follow]
    omega
  | chain S H R b =>
    have := budget Q hs
    have := spent Q h
    have := count_limit hq hs
    have := balance Q (chain_next h).1
    have := card_sdiff_add_card_inter Q S
    have hle : (Q ∩ B).card ≤ (hits Q S B).card := by
      unfold hits
      split
      · rename_i he
        simp [he]
      exact le_rfl
    simp only [eligible,follow]
    omega

private lemma no_eligible {s : Place} (ht : ¬(moves s).Nonempty) : ¬eligible Q s := by
  intro h
  apply ht
  cases s with
  | cluster S =>
    simp only [eligible] at h
    have hle : (Q ∩ S).card ≤ S.card := card_le_card inter_subset_right
    obtain ⟨x,hx⟩ := card_pos.mp (show S.card > 0 by omega)
    exact ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      singleton_nonempty x, fun he => by have := congrArg Finset.card he; rw [card_singleton] at this; omega⟩⟩
  | chain S H R b =>
    cases b with
    | true => exact ⟨∅,by simp [moves]⟩
    | false =>
      simp only [eligible,pending,Bool.false_eq_true,ite_false] at h
      have hle : (Q ∩ R).card ≤ R.card := card_le_card inter_subset_right
      exact ⟨R, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, Or.inl (card_pos.mp (by omega))⟩⟩

open scoped Classical

theorem ownership (Q : GroupSet) (s : Place) (t : Plan) (hq : Q.card = 4)
    (hs : coherent s) (ht : Permitted s t) :
    (views Q s t).length = if eligible Q s then 1 else 0 := by
  induction ht with
  | stop h => simp [views, no_eligible (Q := Q) h]
  | @take s B f r h hf hr ihf ihr =>
    obtain ⟨h₁,h₂⟩ := eligible_children hq hs h
    simp only [views,List.length_append,ihf trivial,ihr (coherent_next hs h),localView,owner]
    by_cases hm : eligible Q (.cluster B)
    · simp [hm,(h₁ hm).1,(h₁ hm).2]
    by_cases hw : eligible Q (follow s B)
    · simp [hm,hw,h₂ hw]
    by_cases hg : eligible Q s <;> simp [hm,hw,hg]

theorem unique_view (X : GroupSet) (x : ℕ) (t : Plan) (ht : Permitted (firstPlace X x) t)
    (Q : GroupSet) (h : Q ∈ X.powersetCard 4) :
    ∃ v, views Q (firstPlace X x) t = [v] := by
  obtain ⟨hs,hq⟩ := mem_powersetCard.mp h
  have he : eligible Q (firstPlace X x) := by
    have hh : Q.erase x ⊆ Q ∩ X.erase x := by
      intro z hz
      obtain ⟨hne,hz⟩ := mem_erase.mp hz
      exact mem_inter.mpr ⟨hz,mem_erase.mpr ⟨hne,hs hz⟩⟩
    have hle := card_le_card hh
    unfold firstPlace
    rw [eligible]
    by_cases hx : x ∈ Q
    · rw [card_erase_of_mem hx] at hle
      omega
    rw [erase_eq_of_notMem hx] at hle
    omega
  exact List.length_eq_one_iff.mp ((ownership Q (firstPlace X x) t hq trivial ht).trans (ite_eq_left he))

end GallConsensus
