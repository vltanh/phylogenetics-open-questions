module

public import ClusterCuts.BernoulliBase
public import ClusterCuts.CalibrationDefs

public noncomputable section

namespace ClusterCuts

open Finset
open scoped Classical

theorem uniform_selection_le {α : Type*} (Ω : Finset α) (f : α → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (selected : α → Prop)
    (only : ∀ x ∈ Ω, selected x → rankValue Ω f x ≤ δ) :
    uniformChance Ω selected ≤ δ := by
  let R := Ω.filter selected
  by_cases some : R.Nonempty
  · obtain ⟨x, hx, largest⟩ := exists_max_image R f some
    have sub : R ⊆ Ω.filter (fun y => f y ≤ f x) := by
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy).1, largest y hy⟩
    obtain ⟨mem, chosen⟩ := mem_filter.mp hx
    apply le_trans _ (only x mem chosen)
    unfold rankValue uniformChance
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (card_le_card sub)
  · have empty : R = ∅ := not_nonempty_iff_eq_empty.mp some
    change (R.card : ℝ) / Ω.card ≤ δ
    simpa [empty] using hδ

theorem rank_valid {α : Type*} (Ω : Finset α) (f : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    uniformChance Ω (fun x => rankValue Ω f x ≤ δ) ≤ δ := by
  exact uniform_selection_le Ω f δ hδ _ (fun _ _ h => h)

theorem fixed_count_selection_le {E : Type} (U : Finset E) (n : ℕ) (f : Finset E → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (selected : Finset E → Prop)
    (only : ∀ G ⊆ U, selected G → edgeRank U f G ≤ δ) :
    uniformChance (U.powersetCard n) selected ≤ δ := by
  apply uniform_selection_le _ f δ hδ
  intro G hG selectedG
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hG
  rw [← size]
  exact only G sub selectedG

private theorem count_weight {E : Type} [DecidableEq E] (U : Finset E) (q : ℝ)
    (n : ℕ) (event : Finset E → Prop) :
    chance U (fun _ => q) (fun G => G.card = n ∧ event G) =
      (((U.powersetCard n).filter event).card : ℝ) * (q^n * (1-q)^(U.card-n)) := by
  have subset : (U.powerset.filter fun G => G.card = n ∧ event G) =
      (U.powersetCard n).filter event := by
    ext G
    simp only [mem_filter, mem_powerset, mem_powersetCard, and_assoc]
  rw [chance_eq_sum U (fun _ => q) (fun G => G.card = n ∧ event G), subset]
  have fixed (G) (hG : G ∈ (U.powersetCard n).filter event) :
      graphMass U (fun _ => q) G = q^n * (1-q)^(U.card-n) := by
    obtain ⟨sub,size⟩ := mem_powersetCard.mp (mem_filter.mp hG).1
    rw [graphMass, prod_const, prod_const, card_sdiff_of_subset sub, size]
  rw [sum_congr rfl fixed, sum_const, nsmul_eq_mul]

theorem fixed_count_law {E : Type} [DecidableEq E] (U : Finset E) (q : ℝ)
    (n : ℕ) (event : Finset E → Prop) :
    chance U (fun _ => q) (fun G => G.card = n ∧ event G) =
      uniformChance (U.powersetCard n) event * chance U (fun _ => q) (fun G => G.card = n) := by
  have whole := count_weight U q n (fun _ => True)
  simp only [and_true, filter_true] at whole
  rw [count_weight, whole, uniformChance]
  by_cases mem : (U.powersetCard n).Nonempty
  · have pos : 0 < ((U.powersetCard n).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr mem)
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp mem]
    simp

private theorem chance_count_sum {E : Type} [DecidableEq E] (U : Finset E)
    (p : E → ℝ) (event : Finset E → Prop) :
    (∑ n ∈ range (U.card + 1), chance U p (fun G => G.card = n ∧ event G)) =
      chance U p event := by
  have valid (G) (hG : G ∈ U.powerset.filter event) : G.card ∈ range (U.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp (mem_filter.mp hG).1)))
  apply Eq.trans _ (sum_fiberwise_of_maps_to (g := Finset.card) valid (graphMass U p))
  apply sum_congr rfl
  intro n _
  unfold chance
  apply sum_congr _ (fun _ _ => rfl)
  ext G
  simp only [mem_filter]
  tauto

theorem homogeneous_selection_le {E : Type} [DecidableEq E] (U : Finset E)
    (q : ℝ) (hq : q ∈ Set.Icc 0 1) (f : Finset E → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (selected : Finset E → Prop)
    (only : ∀ G ⊆ U, selected G → edgeRank U f G ≤ δ) :
    chance U (fun _ => q) selected ≤ δ := by
  have all := chance_count_sum U (fun _ => q) (fun _ => True)
  simp only [and_true, chance_true] at all
  rw [← chance_count_sum]
  calc
    _ ≤ ∑ n ∈ range (U.card + 1), δ * chance U (fun _ => q) (fun G => G.card = n) := by
      apply sum_le_sum
      intro n _
      rw [fixed_count_law]
      exact mul_le_mul_of_nonneg_right (fixed_count_selection_le U n f δ hδ selected only)
        (chance_nonneg U (fun _ => q) (fun _ _ => hq) _)
    _ = δ := by rw [← mul_sum, all, mul_one]

private theorem density_denominator {V : Type} [DecidableEq V] {S A : Finset V}
    (ha : ProperSide S A) : 0 < (A.card : ℝ) * (S \ A).card := by
  have h := sdiff_nonempty.mpr ha.2.2
  exact mul_pos (Nat.cast_pos.mpr (card_pos.mpr ha.1)) (Nat.cast_pos.mpr (card_pos.mpr h))

private theorem density_bounds {V : Type} [DecidableEq V] (S : Finset V)
    (G : Finset (V × V)) (A : Finset V) (ha : ProperSide S A) :
    0 ≤ cutDensity S G A ∧ cutDensity S G A ≤ 1 := by
  have pos := density_denominator ha
  unfold cutDensity
  constructor
  · apply div_nonneg _ pos.le
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      unfold weightGraph
      split <;> norm_num
  · rw [div_le_iff₀ pos, one_mul]
    calc
      _ ≤ ∑ _u ∈ A, ∑ _v ∈ S \ A, (1 : ℝ) := by
        apply sum_le_sum
        intro u _
        apply sum_le_sum
        intro v _
        unfold weightGraph
        split <;> norm_num
      _ = _ := by simp

private theorem score_le_iff {V : Type} [DecidableEq V] (S : Finset V)
    (k : ℕ → ℝ) (G : Finset (V × V)) (t : ℝ) (ht : t < 2) :
    splitScore S k G ≤ t ↔
      ∃ A ∈ proposedSides S k G, cutDensity S G A ≤ t := by
  unfold splitScore
  dsimp only
  split
  next h => exact inf'_le_iff h
  next h =>
    rw [not_nonempty_iff_eq_empty] at h
    simp [h, ht.not_ge]

theorem splitScore_zero_iff {V : Type} [DecidableEq V] (S : Finset V)
    (k : ℕ → ℝ) (G : Finset (V × V)) :
    splitScore S k G = 0 ↔ ¬ Robust (weightGraph G) 0 S := by
  have nonneg : 0 ≤ splitScore S k G := by
    unfold splitScore
    dsimp only
    split
    next h => exact le_inf' h _ (fun A ha => (density_bounds S G A (mem_filter.mp ha).2.1).1)
    next => norm_num
  rw [le_antisymm_iff, and_iff_left nonneg, score_le_iff _ _ _ 0 (by norm_num)]
  unfold Robust
  push Not
  constructor
  · rintro ⟨A, ha, low⟩
    have side := (mem_filter.mp ha).2.1
    rw [cutDensity, div_le_iff₀ (density_denominator side), zero_mul] at low
    exact ⟨A, side, low⟩
  · rintro ⟨A, side, low⟩
    refine ⟨A, mem_filter.mpr ⟨mem_powerset.mpr side.2.1, side, low.trans (le_max_left _ _)⟩, ?_⟩
    rw [cutDensity, div_le_iff₀ (density_denominator side), zero_mul]
    exact low

theorem splitScore_le_one_iff {V : Type} [DecidableEq V] (S : Finset V)
    (k : ℕ → ℝ) (G : Finset (V × V)) :
    splitScore S k G ≤ 1 ↔ ¬ Robust (weightGraph G) (max 0 (k S.card)) S := by
  rw [score_le_iff _ _ _ 1 (by norm_num)]
  unfold Robust
  push Not
  constructor
  · rintro ⟨A, ha, _⟩
    exact ⟨A, (mem_filter.mp ha).2⟩
  · rintro ⟨A, side, low⟩
    exact ⟨A, mem_filter.mpr ⟨mem_powerset.mpr side.2.1, side, low⟩, (density_bounds S G A side).2⟩

theorem calibrated_cc_iff {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) :
    calibratedRule S U k δ G = .cc ↔
      edgeRank U (splitScore S k) G ≤ δ ∧ ¬ Robust (weightGraph G) 0 S := by
  rw [← splitScore_zero_iff S k G]
  unfold calibratedRule
  split_ifs <;> simp_all

theorem calibrated_wcc_iff {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) :
    calibratedRule S U k δ G = .wcc ↔
      edgeRank U (splitScore S k) G ≤ δ ∧ Robust (weightGraph G) 0 S ∧
        ¬ Robust (weightGraph G) (k S.card) S := by
  have threshold : Robust (weightGraph G) (max 0 (k S.card)) S ↔
      Robust (weightGraph G) 0 S ∧ Robust (weightGraph G) (k S.card) S := by
    simp only [Robust, max_lt_iff, forall_and]
  have active := (splitScore_zero_iff S k G)
  have low := (splitScore_le_one_iff S k G).trans (not_congr threshold)
  unfold calibratedRule
  split_ifs <;> simp_all

theorem calibrated_split_iff {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (G : Finset (V × V)) :
    calibratedRule S U k δ G ≠ .retain ↔
      edgeRank U (splitScore S k) G ≤ δ ∧ ¬ Robust (weightGraph G) (max 0 (k S.card)) S := by
  rw [← splitScore_le_one_iff S k G]
  unfold calibratedRule
  split_ifs <;> simp_all

theorem calibrated_fixed_count_le {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    uniformChance (U.powersetCard n) (fun G => calibratedRule S U k δ G ≠ .retain) ≤ δ := by
  apply fixed_count_selection_le U n (splitScore S k) δ hδ
  exact fun G _ selected => ((calibrated_split_iff S U k δ G).mp selected).1

theorem calibrated_false_split_le {V : Type} [DecidableEq V] (S : Finset V)
    (U : Finset (V × V)) (k : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    chance U (fun _ => q) (fun G => calibratedRule S U k δ G ≠ .retain) ≤ δ := by
  apply homogeneous_selection_le U q hq (splitScore S k) δ hδ
  exact fun G _ selected => ((calibrated_split_iff S U k δ G).mp selected).1

theorem log10_false_split_le (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    independentEdgeProbability (edgeUniverse (V := Fin m) (· < ·)) (fun _ _ => q)
      (fun G => log10Rule m δ G ≠ .retain) ≤ δ := by
  exact calibrated_false_split_le univ (edgeUniverse (V := Fin m) (· < ·))
    (fun s => Real.log s / Real.log 10) δ hδ q hq

end ClusterCuts
