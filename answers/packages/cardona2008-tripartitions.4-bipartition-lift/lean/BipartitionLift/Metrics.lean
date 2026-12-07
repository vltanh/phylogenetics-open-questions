module

public import BipartitionLift.Graphs

@[expose] public section

open Finset
open scoped Classical

namespace BipartitionLift

private theorem sdiff_card_triangle {A : Type} [DecidableEq A] (s t u : Finset A) :
    (s \ u).card ≤ (s \ t).card + (t \ u).card := by
  refine (card_le_card (t := (s \ t) ∪ (t \ u)) ?_).trans (card_union_le _ _)
  intro a ha
  have ⟨hs, hu⟩ := mem_sdiff.mp ha
  by_cases ht : a ∈ t
  · exact mem_union_right _ (mem_sdiff.mpr ⟨ht, hu⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hs, ht⟩)

private theorem support_triangle {n : ℕ} (G H K : Network n) :
    bipartitionDistance G K ≤ bipartitionDistance G H + bipartitionDistance H K := by
  have h := sdiff_card_triangle G.bipartitions H.bipartitions K.bipartitions
  have h' := sdiff_card_triangle K.bipartitions H.bipartitions G.bipartitions
  unfold bipartitionDistance
  omega

private theorem support_symm {n : ℕ} (G H : Network n) :
    bipartitionDistance G H = bipartitionDistance H G := by
  exact Nat.add_comm _ _

private theorem support_zero_iff {n : ℕ} (G H : Network n) :
    bipartitionDistance G H = 0 ↔ G.bipartitions = H.bipartitions := by
  simp only [bipartitionDistance, Nat.add_eq_zero_iff, card_eq_zero, sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Subset.antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

private theorem indicator_zero_iff {n : ℕ} (G H : Network n) :
    isoIndicator G H = 0 ↔ Isomorphic G H := by
  unfold isoIndicator
  split_ifs <;> simp_all

private theorem indicator_symm {n : ℕ} (G H : Network n) :
    isoIndicator G H = isoIndicator H G := by
  have h : Isomorphic G H ↔ Isomorphic H G := ⟨isomorphic_symm, isomorphic_symm⟩
  simp only [isoIndicator, h]

private theorem indicator_triangle {n : ℕ} (G H K : Network n) :
    isoIndicator G K ≤ isoIndicator G H + isoIndicator H K := by
  unfold isoIndicator
  by_cases hg : Isomorphic G H <;> by_cases hh : Isomorphic H K
  · simp [hg, hh, isomorphic_trans hg hh]
  · by_cases hk : Isomorphic G K <;> simp [hg, hh, hk]
  · by_cases hk : Isomorphic G K <;> simp [hg, hh, hk]
  · by_cases hk : Isomorphic G K <;> simp [hg, hh, hk]

private theorem max_triangle {a b c d e f : ℕ} (h₁ : a ≤ c + e) (h₂ : b ≤ d + f) :
    max a b ≤ max c d + max e f :=
  Nat.max_le.mpr ⟨h₁.trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)),
    h₂.trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))⟩

theorem distance_preserves_positive {n : ℕ} (G H : Network n)
    (h : 0 < bipartitionDistance G H) : distance G H = bipartitionDistance G H := by
  have h₁ : isoIndicator G H ≤ 1 := by unfold isoIndicator; split_ifs <;> simp
  exact max_eq_left (h₁.trans h)

theorem distance_agrees_on_separating_class {n : ℕ} {S : Set (Network n)}
    (hs : ∀ G ∈ S, ∀ H ∈ S, G.bipartitions = H.bipartitions → Isomorphic G H)
    {G H : Network n} (hg : G ∈ S) (hh : H ∈ S) : distance G H = bipartitionDistance G H := by
  by_cases h : 0 < bipartitionDistance G H
  · exact distance_preserves_positive G H h
  · have he := (support_zero_iff G H).mp (Nat.eq_zero_of_not_pos h)
    have hi := (indicator_zero_iff G H).mpr (hs G hg H hh he)
    simp [distance, hi]

theorem least_integer_metric_majorant (n : ℕ) :
    NetworkMetric (distance (n := n)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → 0 < bipartitionDistance G H →
      distance G H = bipartitionDistance G H) ∧
    (∀ d : Network n → Network n → ℕ, NetworkMetric d →
      (∀ G H, G.Valid → H.Valid → bipartitionDistance G H ≤ d G H) →
      ∀ G H, G.Valid → H.Valid → distance G H ≤ d G H) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun G H _ _ => distance_preserves_positive G H, ?_⟩
  · intro G H _ _
    constructor
    · intro hz
      apply (indicator_zero_iff G H).mp
      exact Nat.eq_zero_of_le_zero ((le_max_right _ _).trans_eq hz)
    · intro hi
      have h₁ := (support_zero_iff G H).mpr (bipartitions_preserved hi)
      have h₂ := (indicator_zero_iff G H).mpr hi
      simp [distance, h₁, h₂]
  · intro G H _ _
    unfold distance
    rw [support_symm G H, indicator_symm G H]
  · intro G H K _ _ _
    exact max_triangle (support_triangle G H K) (indicator_triangle G H K)
  · intro d hd hd' G H hG hH
    apply Nat.max_le.mpr
    refine ⟨hd' G H hG hH, ?_⟩
    unfold isoIndicator
    split_ifs with hi
    · exact Nat.zero_le _
    · exact Nat.pos_of_ne_zero (fun hz => hi ((hd.1 G H hG hH).mp hz))

private theorem multiplicity_zero_of_not_mem {n : ℕ} (G : Network n) {C : Finset (Fin n)}
    (hC : C ∉ G.bipartitions) : G.clusterMultiplicity C = 0 := by
  unfold Network.clusterMultiplicity
  apply sum_eq_zero
  intro v _
  split_ifs with h
  · have hh (u : G.Vertex) : G.arc u v ≠ true := by
      intro hu
      exact hC (mem_image.mpr ⟨v, mem_filter.mpr ⟨@mem_univ G.Vertex G.finite v, u, hu⟩, h⟩)
    simp [Network.inDegree, hh]
  · rfl

private theorem multiset_distance_universal {n : ℕ} (G H : Network n) :
    bipartitionMultisetDistance G H = ∑ C : Finset (Fin n),
      ((G.clusterMultiplicity C - H.clusterMultiplicity C) +
       (H.clusterMultiplicity C - G.clusterMultiplicity C)) := by
  unfold bipartitionMultisetDistance
  apply sum_subset (subset_univ _)
  intro C _ hh
  simp [multiplicity_zero_of_not_mem G (fun h => hh (mem_union_left _ h)),
    multiplicity_zero_of_not_mem H (fun h => hh (mem_union_right _ h))]

private theorem multiset_triangle {n : ℕ} (G H K : Network n) :
    bipartitionMultisetDistance G K ≤
      bipartitionMultisetDistance G H + bipartitionMultisetDistance H K := by
  simp only [multiset_distance_universal, ← sum_add_distrib]
  refine sum_le_sum fun C _ => ?_
  have h (a b c : ℕ) : a - c + (c - a) ≤ a - b + (b - a) + (b - c + (c - b)) := by
    omega
  exact h _ _ _

private theorem capped_triangle {a b c d : ℕ} (h : a ≤ b + c) :
    min d a ≤ min d b + min d c := by
  omega

private theorem within_triangle {n : ℕ} (G H K : Network n) :
    max (isoIndicator G K) (min 2 (bipartitionMultisetDistance G K)) ≤
      max (isoIndicator G H) (min 2 (bipartitionMultisetDistance G H)) +
      max (isoIndicator H K) (min 2 (bipartitionMultisetDistance H K)) :=
  max_triangle (indicator_triangle G H K) (capped_triangle (multiset_triangle G H K))

private theorem within_le_two {n : ℕ} (G H : Network n) :
    max (isoIndicator G H) (min 2 (bipartitionMultisetDistance G H)) ≤ 2 := by
  apply Nat.max_le.mpr
  exact ⟨by unfold isoIndicator; split_ifs <;> simp, min_le_left _ _⟩

theorem multiplicity_lift_metric (n : ℕ) :
    NetworkMetric (multiplicityLift (n := n)) ∧
    (∀ G H : Network n, G.Valid → H.Valid → 0 < bipartitionDistance G H →
      multiplicityLift G H = bipartitionDistance G H) := by
  have hpos (G H : Network n) (h : G.bipartitions ≠ H.bipartitions) :
      0 < bipartitionDistance G H :=
    Nat.pos_of_ne_zero (fun hz => h ((support_zero_iff G H).mp hz))
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro G H _ _
    constructor
    · intro hz
      unfold multiplicityLift at hz
      split_ifs at hz with h
      · exact (indicator_zero_iff G H).mp (Nat.eq_zero_of_le_zero ((le_max_left _ _).trans_eq hz))
      · exact False.elim ((hpos G H h).ne' hz)
    · intro hi
      have h := bipartitions_preserved hi
      have hzero := (indicator_zero_iff G H).mpr hi
      have hm : bipartitionMultisetDistance G H = 0 := by
        simp [multiset_distance_universal, cluster_multiplicity_preserved hi]
      simp [multiplicityLift, h, hzero, hm]
  · intro G H _ _
    have hm : bipartitionMultisetDistance G H = bipartitionMultisetDistance H G := by
      simp [multiset_distance_universal, Nat.add_comm]
    unfold multiplicityLift
    rw [indicator_symm G H, hm, support_symm G H]
    simp [eq_comm]
  · intro G H K _ _ _
    unfold multiplicityLift
    by_cases hGH : G.bipartitions = H.bipartitions <;>
      by_cases hHK : H.bipartitions = K.bipartitions
    · simpa [hGH, hHK] using within_triangle G H K
    · have hGK : G.bipartitions ≠ K.bipartitions := fun he => hHK (hGH.symm.trans he)
      have hd : bipartitionDistance G K = bipartitionDistance H K := by simp [bipartitionDistance, hGH]
      simp only [ite_eq_left hGH, ite_eq_right hHK, ite_eq_right hGK, hd]
      exact Nat.le_add_left _ _
    · have hGK : G.bipartitions ≠ K.bipartitions := fun he => hGH (he.trans hHK.symm)
      have hd : bipartitionDistance G K = bipartitionDistance G H := by simp [bipartitionDistance, hHK]
      simp only [ite_eq_right hGH, ite_eq_left hHK, ite_eq_right hGK, hd]
      exact Nat.le_add_right _ _
    · by_cases hGK : G.bipartitions = K.bipartitions
      · simp only [ite_eq_right hGH, ite_eq_right hHK, ite_eq_left hGK]
        exact (within_le_two G K).trans (by have h₁ := hpos G H hGH; have h₂ := hpos H K hHK; omega)
      · simpa [hGH, hHK, hGK] using support_triangle G H K
  · intro G H _ _ h
    have hd : G.bipartitions ≠ H.bipartitions := fun he => h.ne' ((support_zero_iff G H).mpr he)
    simp [multiplicityLift, hd]

end BipartitionLift
