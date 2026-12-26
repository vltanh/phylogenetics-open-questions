module

public import NoisyOrder.Defs

@[expose] public section

namespace NoisyOrder

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem changes_iff_cut (e S : Finset α) (he : e.card = 2) :
    (∃ a ∈ e, ∃ b ∈ e, bitColumn S a ≠ bitColumn S b) ↔ (e ∩ S).card = 1 := by
  rcases Finset.card_eq_two.mp he with ⟨a, b, hab, rfl⟩
  rw [Finset.inter_comm]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [bitColumn, Finset.insert_inter, Finset.inter_singleton, ha, hb, hab]

theorem literal_breaks_eq (C : Edges α) (hC : Valid C) (S : Finset α) :
    literalBreaks C (bitColumn S) = breaks C S := by
  unfold literalBreaks breaks cutEdges
  congr 1
  apply Finset.filter_congr
  intro e he
  exact changes_iff_cut e S (hC e he)

theorem regular_handshake (A : Edges α) (hA : Valid A) (d : ℕ)
    (hd : ∀ a, degree A a = d) : 2 * A.card = d * Fintype.card α := by
  have h₁ : (∑ e ∈ A, e.card) = Fintype.card α * d :=
    Finset.sum_card (by simpa [degree, incidence] using hd)
  have h₂ : (∑ e ∈ A, e.card) = A.card * 2 := Finset.sum_const_nat hA
  calc
    2 * A.card = A.card * 2 := Nat.mul_comm _ _
    _ = ∑ e ∈ A, e.card := h₂.symm
    _ = Fintype.card α * d := h₁
    _ = d * Fintype.card α := Nat.mul_comm _ _

theorem circle_card (C : Edges α) (hC : Circular C) : C.card = Fintype.card α := by
  have h := regular_handshake C hC.valid 2 hC.regular
  omega

theorem valid_subset_patterns (C : Edges α) (hC : Valid C) : C ⊆ pairPatterns := by
  intro e he
  simp only [pairPatterns, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact hC e he

theorem patterns_card : (pairPatterns (α := α)).card = (Fintype.card α).choose 2 := by
  simp [pairPatterns]

theorem inter_pair_one (e : Finset α) (a b : α) (hab : a ≠ b) :
    (e ∩ {a, b}).card = 1 ↔ (a ∈ e ∧ b ∉ e) ∨ (b ∈ e ∧ a ∉ e) := by
  by_cases ha : a ∈ e <;> by_cases hb : b ∈ e <;>
    simp [Finset.insert_inter, Finset.inter_singleton, ha, hb, hab]

theorem cut_pair (C : Edges α) (a b : α) (hab : a ≠ b) :
    cutEdges C {a, b} =
      (incidence C a \ incidence C b) ∪ (incidence C b \ incidence C a) := by
  ext e
  by_cases he : e ∈ C
  · simp [cutEdges, incidence, inter_pair_one e a b hab, he]
  · simp [cutEdges, incidence, he]

theorem incidence_inter (C : Edges α) (hC : Valid C) (a b : α) (hab : a ≠ b) :
    incidence C a ∩ incidence C b = if {a, b} ∈ C then {{a, b}} else ∅ := by
  have heq : ∀ e ∈ C, a ∈ e → b ∈ e → e = {a, b} := by
    intro e he ha hb
    have hsub : ({a, b} : Finset α) ⊆ e :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by simp [hC e he, hab])).symm
  ext e
  by_cases hp : ({a, b} : Finset α) ∈ C
  · simp only [hp, if_true, Finset.mem_inter, incidence, Finset.mem_filter,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨he, ha⟩, ⟨_, hb⟩⟩
      exact heq e he ha hb
    · rintro rfl
      simp [hp]
  · simp only [hp, if_false, Finset.mem_inter, incidence, Finset.mem_filter,
      Finset.notMem_empty, iff_false]
    rintro ⟨⟨he, ha⟩, ⟨_, hb⟩⟩
    exact hp ((heq e he ha hb) ▸ he)

theorem doubleton_breaks (C : Edges α) (hC : Circular C) (S : Finset α)
    (hS : S.card = 2) : breaks C S = if S ∈ C then 2 else 4 := by
  rcases Finset.card_eq_two.mp hS with ⟨a, b, hab, rfl⟩
  have hdis : Disjoint (incidence C a \ incidence C b) (incidence C b \ incidence C a) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  have hcut : breaks C {a, b} =
      (incidence C a \ incidence C b).card + (incidence C b \ incidence C a).card := by
    rw [breaks, cut_pair C a b hab, Finset.card_union_of_disjoint hdis]
  have hi := incidence_inter C hC.valid a b hab
  have h₁ := Finset.card_sdiff_add_card_inter (incidence C a) (incidence C b)
  have h₂ := Finset.card_sdiff_add_card_inter (incidence C b) (incidence C a)
  have ha : (incidence C a).card = 2 := hC.regular a
  have hb : (incidence C b).card = 2 := hC.regular b
  rw [Finset.inter_comm (incidence C b) (incidence C a), hi] at h₂
  rw [hi] at h₁
  by_cases h : ({a, b} : Finset α) ∈ C <;> simp only [h, if_true, if_false,
    Finset.card_singleton, Finset.card_empty] at h₁ h₂ ⊢ <;> omega

theorem shuffle_winners (C : Edges α) (hC : Circular C) (S : Finset α)
    (hS : S.card = 2) :
    (pairPatterns.filter fun T => breaks C S < breaks C T) =
      if S ∈ C then pairPatterns \ C else ∅ := by
  ext T
  by_cases hT : T ∈ (pairPatterns (α := α))
  · have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
    rw [Finset.mem_filter, doubleton_breaks C hC S hS, doubleton_breaks C hC T hTc]
    by_cases hs : S ∈ C <;> by_cases ht : T ∈ C <;> simp [hs, ht, hT]
  · by_cases hs : S ∈ C <;> simp [hT, hs]

theorem exact_score (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) :
    exactScore C S = if S ∈ C then adjacencyScore (Fintype.card α) else 0 := by
  have hsub := valid_subset_patterns C hC.valid
  have hle : Fintype.card α ≤ (Fintype.card α).choose 2 := by
    simpa [circle_card C hC, patterns_card] using Finset.card_le_card hsub
  have hnq : (4 : ℚ) ≤ (Fintype.card α : ℚ) := by exact_mod_cast hn
  have hn0 : (Fintype.card α : ℚ) ≠ 0 := by linarith
  have hn1 : (Fintype.card α : ℚ) - 1 ≠ 0 := by linarith
  unfold exactScore
  rw [shuffle_winners C hC S hS]
  by_cases hs : S ∈ C
  · simp only [hs, if_true, Finset.card_sdiff_of_subset hsub, circle_card C hC, patterns_card]
    rw [Nat.cast_sub hle, Nat.cast_choose_two]
    unfold adjacencyScore
    field_simp [hn0, hn1]
    <;> ring
  · simp [hs]

theorem adjacency_score_range (hn : 4 ≤ Fintype.card α) :
    0 < adjacencyScore (Fintype.card α) ∧ adjacencyScore (Fintype.card α) < 1 := by
  have hnq : (4 : ℚ) ≤ (Fintype.card α : ℚ) := by exact_mod_cast hn
  have hd : 0 < (Fintype.card α : ℚ) - 1 := by linarith
  constructor
  · exact div_pos (by linarith) hd
  · apply (div_lt_iff₀ hd).mpr
    linarith

theorem four_fifths_cutoff (hn : 12 ≤ Fintype.card α) :
    (4 / 5 : ℚ) < adjacencyScore (Fintype.card α) := by
  have hnq : (12 : ℚ) ≤ (Fintype.card α : ℚ) := by exact_mod_cast hn
  have hd : 0 < (Fintype.card α : ℚ) - 1 := by linarith
  apply (lt_div_iff₀ hd).mpr
  linarith

theorem retention_iff (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    τ ≤ exactScore C S ↔ S ∈ C := by
  rw [exact_score hn C hC S hS]
  by_cases h : S ∈ C <;> simp [h, hcut, not_le.mpr hτ]

theorem strict_retention_iff (hn : 4 ≤ Fintype.card α) (C : Edges α) (hC : Circular C)
    (S : Finset α) (hS : S.card = 2) (τ : ℚ) (hτ : 0 ≤ τ)
    (hcut : τ < adjacencyScore (Fintype.card α)) :
    τ < exactScore C S ↔ S ∈ C := by
  rw [exact_score hn C hC S hS]
  by_cases h : S ∈ C <;> simp [h, hcut, not_lt.mpr hτ]

theorem retained_eq_inter (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) : retained C A τ = A ∩ C := by
  ext S
  by_cases h : S ∈ A
  · simp [retained, h, retention_iff hn C hC S (hA S h) τ hτ hcut]
  · simp [retained, h]

theorem retained_bound (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card ≤ Fintype.card α := by
  rw [retained_eq_inter hn C A hC hA τ hτ hcut, ← circle_card C hC]
  exact Finset.card_le_card Finset.inter_subset_right

theorem retains_n_iff (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card = Fintype.card α ↔ C ⊆ A := by
  rw [retained_eq_inter hn C A hC hA τ hτ hcut, ← circle_card C hC,
    Finset.inter_comm A C]
  constructor
  · intro h
    have heq : C ∩ A = C :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    intro e he
    have hmem : e ∈ C ∩ A := by rwa [heq]
    exact (Finset.mem_inter.mp hmem).2
  · intro h
    rw [Finset.inter_eq_left.mpr h]

theorem hamiltonian_reduction (hn : 4 ≤ Fintype.card α) (A : Edges α)
    (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    Hamiltonian A ↔ ∃ C, Circular C ∧ (retained C A τ).card = Fintype.card α := by
  constructor
  · rintro ⟨C, hC, hsub⟩
    exact ⟨C, hC, (retains_n_iff hn C A hC hA τ hτ hcut).mpr hsub⟩
  · rintro ⟨C, hC, hcount⟩
    exact ⟨C, hC, (retains_n_iff hn C A hC hA τ hτ hcut).mp hcount⟩

theorem row_ones_eq_degree (A : Edges α) (a : α) : rowOnes A a = degree A a := by
  simp [rowOnes, degree, incidence, bitColumn]

theorem cubic_encoding (A : Edges α) (hA : Valid A)
    (hd : ∀ a, degree A a = 3) :
    (∀ a, rowOnes A a = 3) ∧ 2 * A.card = 3 * Fintype.card α := by
  exact ⟨fun a => (row_ones_eq_degree A a).trans (hd a), regular_handshake A hA 3 hd⟩

theorem cost12_formula (C A : Edges α) : tourCost12 C A = C.card + (C \ A).card := by
  calc
    tourCost12 C A = ∑ e ∈ C, (1 + if e ∉ A then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : e ∈ A <;> simp [h]
    _ = C.card + (C.filter fun e => e ∉ A).card := by
      rw [Finset.sum_add_distrib, Finset.card_filter]
      simp
    _ = C.card + (C \ A).card := by
      congr 2
      ext e
      simp

theorem tsp_identity (hn : 4 ≤ Fintype.card α) (C A : Edges α)
    (hC : Circular C) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card + tourCost12 C A = 2 * Fintype.card α := by
  rw [retained_eq_inter hn C A hC hA τ hτ hcut, cost12_formula,
    Finset.inter_comm A C]
  have h := Finset.card_sdiff_add_card_inter C A
  have hc := circle_card C hC
  omega

theorem same_optimum_orders (hn : 4 ≤ Fintype.card α) (C D A : Edges α)
    (hC : Circular C) (hD : Circular D) (hA : Valid A) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    (retained C A τ).card ≤ (retained D A τ).card ↔ tourCost12 D A ≤ tourCost12 C A := by
  have hc := tsp_identity hn C A hC hA τ hτ hcut
  have hd := tsp_identity hn D A hD hA τ hτ hcut
  omega

variable {J : Type*} [Fintype J]

theorem compressed_weight (C : Edges α) (P : J → Finset α) (w : J → ℚ) :
    weightedTour C P w = ∑ j, if P j ∈ C then w j else 0 := by
  unfold weightedTour edgeWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp

theorem weighted_tsp_identity (hn : 4 ≤ Fintype.card α) (C : Edges α)
    (hC : Circular C) (P : J → Finset α) (hP : ∀ j, (P j).card = 2)
    (w : J → ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hcut : τ ≤ adjacencyScore (Fintype.card α)) :
    weightedRetained C P w τ = weightedTour C P w := by
  rw [compressed_weight]
  unfold weightedRetained
  apply Finset.sum_congr rfl
  intro j hj
  simp only [retention_iff hn C hC (P j) (hP j) τ hτ hcut]

theorem score_tsp_identity (hn : 4 ≤ Fintype.card α) (C : Edges α)
    (hC : Circular C) (P : J → Finset α) (hP : ∀ j, (P j).card = 2)
    (w : J → ℚ) :
    weightedScore C P w = adjacencyScore (Fintype.card α) * weightedTour C P w := by
  rw [compressed_weight]
  unfold weightedScore
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [exact_score hn C hC (P j) (hP j)]
  by_cases h : P j ∈ C <;> simp [h, mul_comm]

end NoisyOrder
