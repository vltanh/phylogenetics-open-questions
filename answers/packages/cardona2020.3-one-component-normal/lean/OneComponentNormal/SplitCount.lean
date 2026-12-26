module

public import OneComponentNormal.Recurrence
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace OneComponentNormal.Core

open scoped BigOperators

/-- Ordering a proper leaf split is equivalent to retaining the least label on the left. -/
theorem mem_leafSplits_iff_min (U A : Finset ℕ) (hU : U.Nonempty) :
    A ∈ leafSplits U ↔ A ⊆ U ∧ (U \ A).Nonempty ∧ U.min' hU ∈ A := by
  rw [mem_leafSplits]
  constructor
  · rintro ⟨hAU, hright, a, ha, ham⟩
    refine ⟨hAU, hright, ?_⟩
    by_contra hm
    have hlt := ham _ (Finset.mem_sdiff.mpr ⟨U.min'_mem hU, hm⟩)
    have hle := U.min'_le a (hAU ha)
    omega
  · rintro ⟨hAU, hright, hm⟩
    refine ⟨hAU, hright, U.min' hU, hm, ?_⟩
    intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hbU, hbA⟩
    have hle := U.min'_le b hbU
    have hne : U.min' hU ≠ b := by rintro rfl; exact hbA hm
    omega

/-- Exact binomial coefficient for every nonempty proper leaf-split size. -/
theorem card_leafSplits_fiber (U : Finset ℕ) (a : ℕ)
    (ha : 1 ≤ a) (haU : a < U.card) :
    ((leafSplits U).filter (fun A => A.card = a)).card =
      (U.card - 1).choose (a - 1) := by
  have hU : U.Nonempty := Finset.card_pos.mp (by omega)
  have he : (leafSplits U).filter (fun A => A.card = a) =
      (U.powersetCard a).filter (fun A => {U.min' hU} ⊆ A) := by
    ext A
    simp only [Finset.mem_filter, mem_leafSplits_iff_min U A hU,
      Finset.mem_powersetCard, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨⟨hAU, _, hm⟩, hc⟩
      exact ⟨⟨hAU, hc⟩, hm⟩
    · rintro ⟨⟨hAU, hc⟩, hm⟩
      refine ⟨⟨hAU, ?_, hm⟩, hc⟩
      exact Finset.sdiff_nonempty_of_card_lt_card (hc ▸ haU)
  rw [he]
  simpa using Finset.card_filter_powersetCard_subset {U.min' hU} U a
    (by simpa using U.min'_mem hU) (by simpa using ha)

/-- The recurrence has no zero-sized or improper leaf-side states. -/
theorem leafSplits_card_bounds {U A : Finset ℕ} (hA : A ∈ leafSplits U) :
    1 ≤ A.card ∧ A.card < U.card := by
  rcases (mem_leafSplits U A).mp hA with ⟨hAU, hright, a, ha, _⟩
  have hleft := Finset.card_pos.mpr ⟨a, ha⟩
  have hr := Finset.card_pos.mpr hright
  have hdiff := Finset.card_sdiff_of_subset hAU
  omega

/-- Aggregate all ordered leaf splits by their size, including empty boundary cases. -/
theorem sum_leafSplits_apply_card (U : Finset ℕ) (f : ℕ → ℕ) :
    ∑ A ∈ leafSplits U, f A.card =
      ∑ a ∈ Finset.Ico 1 U.card, (U.card - 1).choose (a - 1) * f a := by
  calc
    _ = ∑ a ∈ Finset.Ico 1 U.card,
        ∑ A ∈ (leafSplits U).filter (fun A => A.card = a), f A.card := by
      refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
      intro A hA
      exact Finset.mem_Ico.mpr (leafSplits_card_bounds hA)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      calc
        _ = ∑ _A ∈ (leafSplits U).filter (fun A => A.card = a), f a := by
          apply Finset.sum_congr rfl
          intro A hA
          rw [(Finset.mem_filter.mp hA).2]
        _ = _ := by
          simp [card_leafSplits_fiber U a (Finset.mem_Ico.mp ha).1
            (Finset.mem_Ico.mp ha).2]

end OneComponentNormal.Core
