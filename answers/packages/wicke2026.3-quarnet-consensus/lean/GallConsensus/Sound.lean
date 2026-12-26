module

public import GallConsensus.Charge

@[expose] public noncomputable section

namespace GallConsensus
open Finset

variable {Q S H R B : GroupSet} {b : Bool}

lemma suffix_count (Q : GroupSet) (hs : coherent (.chain S H R b)) (B : GroupSet) :
    (suffixSet Q S R B b).card = pending Q S (R \ B) (if B = ∅ then false else b) := by
  have hd : Disjoint (Q ∩ (R \ B)) (Q \ S) := by
    rw [coherent] at hs
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact (mem_sdiff.mp hz').2 (mem_sdiff.mp (hs.2 (mem_sdiff.mp (mem_inter.mp hz).2).1)).1
  by_cases he : B = ∅
  · simp [suffixSet,pending,he]
  cases b <;> simp [suffixSet,pending,he,card_union_of_disjoint hd]

theorem local_shape (Q : GroupSet) (s : Place) (B : GroupSet) (hq : Q.card = 4)
    (hs : coherent s) (h : B ∈ moves s) (ho : owner Q s B) :
    wellFormed Q (call Q s B) := by
  cases s with
  | cluster S =>
    exact ⟨Q ∩ B,inter_subset_left,((hybrid_owner Q S B hq h).mp ho).2,rfl⟩
  | chain S H R b =>
    obtain ⟨_,hh,ht,hp,hu⟩ := (crossing_owner Q S H R b B hq hs h).mp ho
    have hl := spent Q h
    have hq' := Nat.sub_add_cancel (count_limit hq hs)
    have he : hits Q S B ⊆ Q := by
      rw [hits]
      split
      · exact sdiff_subset
      exact inter_subset_left
    rw [call]
    split
    · rename_i h₂
      exact ⟨_,he,h₂,rfl⟩
    split
    · rename_i h₁
      refine ⟨inter_subset_left,he,h₁,by omega,?_⟩
      rw [coherent] at hs
      refine disjoint_left.mpr fun z hz hz' => ?_
      rw [hits] at hz'
      split at hz'
      · exact (mem_sdiff.mp hz').2 (hs.1 (mem_inter.mp hz).2)
      exact (mem_sdiff.mp (hs.2 ((chain_next h).1 (mem_inter.mp hz').2))).2 (mem_inter.mp hz).2
    refine ⟨suffixSet Q S R B b,?_,?_,rfl⟩
    · unfold suffixSet
      exact union_subset inter_subset_left (by split <;> first | exact sdiff_subset | exact empty_subset _)
    rw [suffix_count Q hs B]
    omega

lemma valid_views {s : Place} {t : Plan} (hq : Q.card = 4) (hs : coherent s)
    (ht : Permitted s t) {v : View} (h : v ∈ views Q s t) : wellFormed Q v := by
  induction ht with
  | stop => simp [views] at h
  | @take s B f r hm hf hr ihf ihr =>
    simp only [views,List.mem_append] at h
    rcases h with (h|h)|h
    · rw [localView] at h
      split at h
      · rename_i ho
        rw [List.mem_singleton.mp h]
        exact local_shape Q s B hq hs hm ho
      contradiction
    · exact ihf trivial h
    exact ihr (coherent_next hs hm) h

theorem decoded_quartet (X : GroupSet) (x : ℕ) (t : Plan) (ht : Permitted (firstPlace X x) t)
    (Q : GroupSet) (h : Q ∈ X.powersetCard 4) :
    ∃ v, views Q (firstPlace X x) t = [v] ∧ wellFormed Q v := by
  obtain ⟨v,hv⟩ := unique_view X x t ht Q h
  exact ⟨v,hv,valid_views (s := firstPlace X x) (mem_powersetCard.mp h).2 trivial ht
    (by simp [hv])⟩

theorem plurality_recovery (X : GroupSet) (counts : Penalty) (total : GroupSet → ℕ)
    (x y : ℕ) (t u : Plan) (ht : Permitted (firstPlace X x) t) (hx : x ∈ X)
    (hu : winner X (frequencyLoss counts total) y u)
    (hp : ∀ Q ∈ X.powersetCard 4, ∀ v ∈ views Q (firstPlace X x) t, counts Q v ≤ total Q ∧
      ∀ w, wellFormed Q w → w ≠ v → counts Q w < counts Q v) :
    ∀ Q ∈ X.powersetCard 4, views Q (firstPlace X y) u = views Q (firstPlace X x) t := by
  let C := frequencyLoss counts total
  let cost (z : ℕ) (p : Plan) (Q : GroupSet) := viewScore C Q (views Q (firstPlace X z) p)
  have compare (Q : GroupSet) (h : Q ∈ X.powersetCard 4) :
      cost x t Q ≤ cost y u Q ∧
        (views Q (firstPlace X y) u ≠ views Q (firstPlace X x) t → cost x t Q < cost y u Q) := by
    obtain ⟨v,hv⟩ := unique_view X x t ht Q h
    obtain ⟨w,hw,hw'⟩ := decoded_quartet X y u hu.2.1 Q h
    obtain ⟨hb,hs⟩ := hp Q h v (by simp [hv])
    simp only [cost,C,viewScore,hv,hw,List.map_singleton,List.sum_singleton,frequencyLoss]
    by_cases he : w = v
    · simp [he]
    have := hs w hw' he
    omega
  intro Q h
  by_contra hne
  exact (not_lt_of_ge (hu.2.2 x hx t ht))
    (sum_lt_sum (f := cost x t) (g := cost y u) (fun q hq => (compare q hq).1)
      ⟨Q,h,(compare Q h).2 hne⟩)

end GallConsensus
