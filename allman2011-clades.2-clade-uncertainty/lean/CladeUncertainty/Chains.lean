import CladeUncertainty.Defs

namespace CladeUncertainty
open Finset

variable {α : Type*} [DecidableEq α]

private theorem outside_of_hit {H : Finset (Finset α)} {A C D : Finset α} {a b : α}
    (h : D ∈ hits H (outsideSelector A C) a b) : D \ A = C := by
  have hk := (mem_filter.mp h).2.1
  simpa only [outsideSelector, decide_eq_true_eq] using hk

private theorem common_of_hit {H : Finset (Finset α)} {A C D : Finset α} {a b c : α}
    (hc : c ∈ C) (h : D ∈ hits H (outsideSelector A C) a b) : c ∈ D := by
  have eq := outside_of_hit h
  exact (mem_sdiff.mp (eq.symm ▸ hc)).1

/-- The positive and negative clade chains cannot both occur in one rooted
gene hierarchy when the prescribed outside set is nonempty. -/
theorem opposite_hits_impossible (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α)
    (D E : Finset α) (hd : D ∈ hits H (outsideSelector A C) a b)
    (he : E ∈ hits H (outsideSelector A C) b a) : False := by
  obtain ⟨c, hc⟩ := nonempty
  have cd := common_of_hit hc hd
  have ce := common_of_hit hc he
  obtain ⟨dh, _, da, db⟩ := mem_filter.mp hd
  obtain ⟨eh, _, eb, ea⟩ := mem_filter.mp he
  rcases lam D dh E eh with sub | sub | dis
  · exact ea (sub da)
  · exact db (sub eb)
  · exact disjoint_left.mp dis cd ce

theorem hit_chain (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α)
    (D E : Finset α) (hd : D ∈ hits H (outsideSelector A C) a b)
    (he : E ∈ hits H (outsideSelector A C) a b) : D ⊆ E ∨ E ⊆ D := by
  rcases lam D (mem_filter.mp hd).1 E (mem_filter.mp he).1 with sub | sub | dis
  · exact Or.inl sub
  · exact Or.inr sub
  · obtain ⟨c, hc⟩ := nonempty
    exact False.elim (disjoint_left.mp dis (common_of_hit hc hd) (common_of_hit hc he))

private theorem same_inside_same_outside {D E A C : Finset α}
    (hd : D \ A = C) (he : E \ A = C) (inside : D ∩ A = E ∩ A) : D = E := by
  ext x
  by_cases hxa : x ∈ A
  · have eq : (x ∈ D ∩ A) ↔ (x ∈ E ∩ A) := by rw [inside]
    simpa [hxa] using eq
  · have eq : (x ∈ D \ A) ↔ (x ∈ E \ A) := by rw [hd, he]
    simpa [hxa] using eq

/-- A selected chain has at most |A|-1 nodes, even though the displayed
invariant is written as a sum over exponentially many subsets. -/
theorem hit_count_bound (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    (hits H (outsideSelector A C) a b).card ≤ A.card - 1 := by
  let F := hits H (outsideSelector A C) a b
  let degree := fun D : Finset α => (D ∩ A).card
  have inj : Set.InjOn degree (↑F : Set (Finset α)) := by
    intro D hd E he same
    have inside : D ∩ A = E ∩ A := by
      rcases hit_chain H lam A C nonempty a b D E hd he with sub | sub
      · apply eq_of_subset_of_card_le
        · intro x hx
          exact mem_inter.mpr ⟨sub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
        · exact Nat.le_of_eq same.symm
      · symm
        apply eq_of_subset_of_card_le
        · intro x hx
          exact mem_inter.mpr ⟨sub (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
        · exact Nat.le_of_eq same
    exact same_inside_same_outside (outside_of_hit hd) (outside_of_hit he) inside
  have sub : F.image degree ⊆ Icc 1 (A.card - 1) := by
    intro k hk
    obtain ⟨D, hd, rfl⟩ := mem_image.mp hk
    obtain ⟨_, _, da, db⟩ := mem_filter.mp hd
    have positive : 0 < (D ∩ A).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨da, ha⟩⟩
    have below : D ∩ A ⊆ A.erase b := by
      intro x hx
      exact mem_erase.mpr ⟨fun eq => db (eq ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have bound := card_le_card below
    rw [card_erase_of_mem hb] at bound
    exact mem_Icc.mpr ⟨positive, bound⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj] at bound
  simpa [Nat.card_Icc] using bound

theorem clade_score_bound (H : Finset (Finset α)) (lam : Laminar H)
    (A C : Finset α) (nonempty : C.Nonempty) (a b : α) (ha : a ∈ A) (hb : b ∈ A) :
    |cladeScore H A C a b| ≤ ((A.card - 1 : ℕ) : ℤ) := by
  have hp := hit_count_bound H lam A C nonempty a b ha hb
  have hm := hit_count_bound H lam A C nonempty b a hb ha
  unfold cladeScore contrast
  apply abs_le.mpr
  constructor <;> omega

end CladeUncertainty
