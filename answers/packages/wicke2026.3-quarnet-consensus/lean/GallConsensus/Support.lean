module

public import GallConsensus.Joint

@[expose] public noncomputable section

namespace GallConsensus
open Finset

theorem support_cost (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View) (m x : ℕ) (t : Plan)
    (hq : Q ∈ X.powersetCard 4) (ht : Permitted (firstPlace X x) t) :
    planScore X (support C Q v m) (firstPlace X x) t = planScore X C (firstPlace X x) t +
      if views Q (firstPlace X x) t = [v] then 0 else m := by
  let extra (R : GroupSet) := if R = Q then
    (if views Q (firstPlace X x) t = [v] then 0 else m) else 0
  have sumE : ∑ R ∈ X.powersetCard 4, extra R =
      (if views Q (firstPlace X x) t = [v] then 0 else m) := by simp [extra,hq]
  unfold planScore
  rw [← sumE, ← sum_add_distrib]
  apply sum_congr rfl
  intro R hR
  obtain ⟨w,hw⟩ := unique_view X x t ht R hR
  by_cases he : R = Q
  · subst R
    by_cases e : w = v <;> simp [viewScore,support,hw,extra,e]
  simp [viewScore,support,hw,extra,he]

theorem conditional_optimum (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View)
    (B : ℕ) (hx : X.Nonempty) (hq : Q ∈ X.powersetCard 4)
    (ha : ∃ x ∈ X, ∃ t, Permitted (firstPlace X x) t ∧ views Q (firstPlace X x) t = [v] ∧
      planScore X C (firstPlace X x) t ≤ B) :
    bestFor X C Q v (consensusValue X (support C Q v (B+1)) hx) := by
  obtain ⟨x,hx',t,ht,he,hb⟩ := exact_consensus X (support C Q v (B+1)) hx
  obtain ⟨y,hy,u,hu,hv,hl⟩ := ha
  have bound := hb y hy u hu
  rw [support_cost _ _ _ _ _ _ _ hq hu,ite_eq_left hv,add_zero,
    support_cost _ _ _ _ _ _ _ hq ht] at bound
  have agree : views Q (firstPlace X x) t = [v] := by
    by_contra h
    rw [ite_eq_right h] at bound
    omega
  refine ⟨⟨x,hx',t,ht,agree,?_⟩,?_⟩
  · rwa [support_cost _ _ _ _ _ _ _ hq ht,ite_eq_left agree,add_zero] at he
  intro z hz w hw eq
  have hr := hb z hz w hw
  rwa [he,support_cost _ _ _ _ _ _ _ hq hw,ite_eq_left eq,add_zero] at hr

theorem vote_threshold (X : GroupSet) (C : Penalty) (Q : GroupSet) (v : View)
    (d m : ℕ) (hx : X.Nonempty) (hq : Q ∈ X.powersetCard 4) (hd : bestFor X C Q v d) :
    (∀ D, increase X C D m → ∀ x t, winner X D x t → views Q (firstPlace X x) t = [v] →
        d - consensusValue X C hx ≤ m) ∧
    increase X C (support C Q v m) m ∧
    (d - consensusValue X C hx ≤ m →
      ∃ x t, winner X (support C Q v m) x t ∧ views Q (firstPlace X x) t = [v]) ∧
    (d - consensusValue X C hx < m →
      ∀ x t, winner X (support C Q v m) x t → views Q (firstPlace X x) t = [v]) := by
  obtain ⟨y,hy,u,hu,he,hb⟩ := exact_consensus X C hx
  obtain ⟨⟨z,hz,w,hw,eq,sc⟩,low⟩ := hd
  have fixed : planScore X (support C Q v m) (firstPlace X z) w = d := by
    rw [support_cost _ _ _ _ _ _ _ hq hw,ite_eq_left eq,add_zero,sc]
  refine ⟨?_,?_,?_,?_⟩
  · intro D hD x t ht e
    have a := low x ht.1 t ht.2.1 e
    have b := (hD x ht.1 t ht.2.1).1
    have c := ht.2.2 y hy u hu
    have f := (hD y hy u hu).2
    omega
  · intro x _ t ht
    rw [support_cost _ _ _ _ _ _ _ hq ht]
    split <;> omega
  · intro hm
    refine ⟨z,w,⟨hz,hw,?_⟩,eq⟩
    intro x h t ht
    rw [fixed,support_cost _ _ _ _ _ _ _ hq ht]
    split
    · simpa using low x h t ht (by assumption)
    have := hb x h t ht
    omega
  · intro hm x t ht
    by_contra hn
    have h := ht.2.2 z hz w hw
    rw [fixed,support_cost _ _ _ _ _ _ _ hq ht.2.1,ite_eq_right hn] at h
    have := hb x ht.1 t ht.2.1
    omega

end GallConsensus
