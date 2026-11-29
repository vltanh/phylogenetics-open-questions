import Rarefaction.Bias

namespace Rarefaction
open Finset

/-- Every small subset has equally many supersets of a specified larger size. -/
theorem sum_nested_samples {α : Type*} [DecidableEq α] (U : Finset α)
    (m l : ℕ) (hml : m ≤ l) (F : Finset α → ℝ) :
    (∑ T ∈ U.powersetCard l, ∑ S ∈ T.powersetCard m, F S) =
      ((U.card-m).choose (l-m) : ℝ) * (∑ S ∈ U.powersetCard m, F S) := by
  have hf (T : Finset α) (hT : T ∈ U.powersetCard l) :
      T.powersetCard m = (U.powersetCard m).filter (fun S => S ⊆ T) := by
    ext S
    simp only [mem_powersetCard, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hT).1, h.2⟩, h.1⟩,
      fun h => ⟨h.2, h.1.2⟩⟩
  calc
    _ = ∑ T ∈ U.powersetCard l, ∑ S ∈ U.powersetCard m,
        if S ⊆ T then F S else 0 := by
      apply sum_congr rfl
      intro T hT
      rw [hf T hT, sum_filter]
    _ = ∑ S ∈ U.powersetCard m, ∑ T ∈ U.powersetCard l,
        if S ⊆ T then F S else 0 := sum_comm
    _ = ∑ S ∈ U.powersetCard m, ((U.card-m).choose (l-m) : ℝ) * F S := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hSU, hSm⟩ := mem_powersetCard.mp hS
      have hc := card_filter_powersetCard_subset S U l hSU (by simpa [hSm] using hml)
      rw [hSm] at hc
      rw [← sum_filter]
      simp [hc, nsmul_eq_mul]
    _ = _ := (mul_sum _ _ _).symm

/-- Subsampling a uniform subsample is exactly uniform direct subsampling. -/
theorem sampleMean_nested {α : Type*} [DecidableEq α] (U : Finset α)
    (m l : ℕ) (hml : m ≤ l) (hlN : l ≤ U.card) (F : Finset α → ℝ) :
    sampleMean U l (fun T => sampleMean T m F) = sampleMean U m F := by
  have hNlm : (U.card.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hlN).ne'
  have hlm : (l.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hml).ne'
  have hNm : (U.card.choose m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hml.trans hlN)).ne'
  have hc : (U.card.choose l : ℝ) * (l.choose m : ℝ) =
      (U.card.choose m : ℝ) * ((U.card-m).choose (l-m) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := U.card) hml
  calc
    sampleMean U l (fun T => sampleMean T m F) =
        ((∑ T ∈ U.powersetCard l, ∑ S ∈ T.powersetCard m, F S) /
          (l.choose m : ℝ)) / (U.card.choose l : ℝ) := by
      unfold sampleMean
      congr 1
      rw [sum_div]
      apply sum_congr rfl
      intro T hT
      dsimp only
      rw [(mem_powersetCard.mp hT).2]
    _ = sampleMean U m F := by
      rw [sum_nested_samples U m l hml F]
      unfold sampleMean
      field_simp
      nlinarith [congrArg (fun z : ℝ => z * (∑ S ∈ U.powersetCard m, F S)) hc]

/-- A concave score of the sample average increases in expectation with sampling depth. -/
theorem concave_depth_monotone {α : Type*} [DecidableEq α]
    (U : Finset α) (m l : ℕ) (hm : 0 < m) (hml : m ≤ l) (hlN : l ≤ U.card)
    (v : α → ℝ) (hv : ∀ i ∈ U, v i ∈ Set.Icc 0 1)
    (g : ℝ → ℝ) (hg : ConcaveOn ℝ (Set.Icc 0 1) g) :
    sampleMean U m (fun S => g ((∑ i ∈ S, v i) / m)) ≤
      sampleMean U l (fun T => g ((∑ i ∈ T, v i) / l)) := by
  rw [← sampleMean_nested U m l hml hlN]
  unfold sampleMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro T hT
  obtain ⟨hTU, hTl⟩ := mem_powersetCard.mp hT
  have h := sampleMean_concave_le T m hm (by simpa [hTl] using hml) v
    (fun i hi => hv i (hTU hi)) g hg
  simpa only [hTl, sampleMean] using h

end Rarefaction
