import UnconditionalPD.SubsetCounting

open scoped Classical

namespace UnconditionalPD
open Finset
variable {I Ω : Type*} [DecidableEq I] [DecidableEq Ω]

theorem sum_count (U A : Finset I) (hAU : A ⊆ U) (m : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ U.powersetCard m, f (S ∩ A).card) =
      ∑ j ∈ range (m+1), ((A.card.choose j * (U.card-A.card).choose (m-j) : ℕ) : ℝ) * f j := by
  have hmap : ∀ S ∈ U.powersetCard m, (S ∩ A).card ∈ range (m+1) := by
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    have hi := card_le_card (inter_subset_left : S ∩ A ⊆ S)
    simp only [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to' hmap f]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  simp [split_fiber_card U A hAU m j hjm, nsmul_eq_mul]

/-- Restricting subset selection by avoiding a cut is itself a powerset-card family. -/
theorem avoid_filter (U A : Finset I) (m : ℕ) :
    (U.powersetCard m).filter (fun S => Disjoint S A) = (U \ A).powersetCard m := by
  ext S
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hSU, hc⟩, hd⟩
    refine ⟨?_, hc⟩
    intro i hi
    exact mem_sdiff.mpr ⟨hSU hi, fun ha => (disjoint_left.mp hd) hi ha⟩
  · rintro ⟨hS, hc⟩
    refine ⟨⟨hS.trans sdiff_subset, hc⟩, ?_⟩
    exact disjoint_left.mpr (fun i hi ha => (mem_sdiff.mp (hS hi)).2 ha)

/-- Actual indicator products equal the observed-cut avoidance indicator. -/
theorem avoid_observed (U S : Finset I) (hSU : S ⊆ U) (A : Finset Ω) (x : I → Ω) :
    avoid A S x = if Disjoint S (observedCut U A x) then 1 else 0 := by
  have hp : (∀ i ∈ S, x i ∉ A) ↔ Disjoint S (observedCut U A x) := by
    rw [disjoint_left]
    constructor
    · intro h i hi ha
      exact h i hi ((mem_filter.mp ha).2)
    · intro h i hi ha
      exact h hi (mem_filter.mpr ⟨hSU hi, ha⟩)
  simp only [avoid, prod_boole, hp]

/-- Exact binomial computation of mean avoidance. -/
theorem meanAvoid_count (U : Finset I) (m : ℕ) (A : Finset Ω) (x : I → Ω) :
    meanAvoid U m A x =
      (((U \ observedCut U A x).card.choose m : ℕ) : ℝ) / (U.card.choose m : ℝ) := by
  unfold meanAvoid
  congr 1
  calc
    (∑ S ∈ U.powersetCard m, avoid A S x) =
        ∑ S ∈ U.powersetCard m, if Disjoint S (observedCut U A x) then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro S hS
      exact avoid_observed U S (mem_powersetCard.mp hS).1 A x
    _ = (((U \ observedCut U A x).card.choose m : ℕ) : ℝ) := by
      rw [← sum_filter, avoid_filter]
      simp

/-- Count-only numerator of the disjoint-pair avoidance probability. -/
theorem disjointAvoid_count (U : Finset I) (m k : ℕ) (A B : Finset Ω) (x : I → Ω) :
    disjointAvoid U m k A B x =
      (∑ S ∈ (U \ observedCut U A x).powersetCard m,
        ((((U \ S) \ observedCut U B x).card.choose k : ℕ) : ℝ)) /
      ((U.card.choose m : ℝ) * ((U.card-m).choose k : ℝ)) := by
  unfold disjointAvoid
  congr 1
  let A' := observedCut U A x
  let B' := observedCut U B x
  have hinner : ∀ S ∈ U.powersetCard m,
      (∑ T ∈ (U \ S).powersetCard k, avoid A S x * avoid B T x) =
      if Disjoint S A' then ((((U \ S) \ B').card.choose k : ℕ) : ℝ) else 0 := by
    intro S hS
    rw [avoid_observed U S (mem_powersetCard.mp hS).1 A x]
    by_cases hd : Disjoint S A'
    · simp only [A', hd, if_pos, one_mul]
      have hi : ∀ T ∈ (U \ S).powersetCard k,
          avoid B T x = if Disjoint T B' then (1 : ℝ) else 0 := by
        intro T hT
        exact avoid_observed U T ((mem_powersetCard.mp hT).1.trans sdiff_subset) B x
      rw [sum_congr rfl hi, ← sum_filter, avoid_filter]
      simp
    · simp [A', hd]
  rw [sum_congr rfl hinner, ← sum_filter, avoid_filter]

/-- The remaining available population depends only on a single intersection count. -/
theorem remaining_card (U A B S : Finset I) (hBU : B ⊆ U)
    (hS : S ⊆ U \ A) :
    ((U \ S) \ B).card = U.card-B.card-(S.card-(S ∩ (B \ A)).card) := by
  have hSU : S ⊆ U := hS.trans sdiff_subset
  have hBA : S ∩ (B \ A) = S ∩ B := by
    ext i
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨hs, hb, _⟩
      exact ⟨hs, hb⟩
    · rintro ⟨hs, hb⟩
      exact ⟨hs, hb, (mem_sdiff.mp (hS hs)).2⟩
  have hdiff : (U \ S) \ B = (U \ B) \ (S \ B) := by
    ext i
    simp only [mem_sdiff]
    tauto
  have hsub : S \ B ⊆ U \ B := sdiff_subset_sdiff hSU (Subset.refl _)
  rw [hdiff, card_sdiff_of_subset hsub, card_sdiff_of_subset hBU]
  rw [card_sdiff, hBA, inter_comm B S]

/-- The practical pair table: m+1 binomial summands, with no subset enumeration. -/
theorem pair_count_table (U A B : Finset I) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (m k : ℕ) :
    (∑ S ∈ (U \ A).powersetCard m, ((((U \ S) \ B).card.choose k : ℕ) : ℝ)) =
      ∑ j ∈ range (m+1),
        (((B \ A).card.choose j * (U.card-A.card-(B \ A).card).choose (m-j) *
          (U.card-B.card-(m-j)).choose k : ℕ) : ℝ) := by
  have hc : B \ A ⊆ U \ A := sdiff_subset_sdiff hBU (Subset.refl _)
  have hf : (∑ S ∈ (U \ A).powersetCard m, ((((U \ S) \ B).card.choose k : ℕ) : ℝ)) =
      ∑ S ∈ (U \ A).powersetCard m,
        (((U.card-B.card-(m-(S ∩ (B \ A)).card)).choose k : ℕ) : ℝ) := by
    apply sum_congr rfl
    intro S hS
    rcases mem_powersetCard.mp hS with ⟨hSU, hSm⟩
    rw [remaining_card U A B S hBU hSU, hSm]
  rw [hf, sum_count (U \ A) (B \ A) hc m (fun j => (((U.card-B.card-(m-j)).choose k : ℕ) : ℝ))]
  simp [card_sdiff_of_subset hAU, Nat.cast_mul, mul_assoc]

/-- Full observation-to-table bridge. -/
theorem disjointAvoid_table (U : Finset I) (m k : ℕ) (A B : Finset Ω) (x : I → Ω) :
    disjointAvoid U m k A B x = pairTable U.card (observedCut U A x).card
      (observedCut U B x).card ((observedCut U B x \ observedCut U A x).card) m k := by
  rw [disjointAvoid_count]
  unfold pairTable
  congr 1
  exact pair_count_table U (observedCut U A x) (observedCut U B x)
    (filter_subset _ _) (filter_subset _ _) m k

end UnconditionalPD
