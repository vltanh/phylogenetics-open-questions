module

public import QuartetConfidence.Cuts
public import QuartetConfidence.Tails

@[expose] public section

open scoped BigOperators

namespace QuartetConfidence

def siteWrong {S : Type} [Fintype S] [DecidableEq S] (π : S → ℝ) (w : Cuts → ℝ) : ℝ :=
  ∑ c, w c * conditionalWrong π c

private theorem site_wrong_nonneg {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (w : Cuts → ℝ) (hw : ∀ c, 0 ≤ w c) : 0 ≤ siteWrong π w := by
  have pair_nonneg : 0 ≤ pairMass π := by
    unfold pairMass
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    split
    · exact le_rfl
    · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold siteWrong
  apply Finset.sum_nonneg
  intro c _
  refine mul_nonneg (hw c) ?_
  unfold conditionalWrong
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (bound_nonneg π hn hs))
    (mul_nonneg (Nat.cast_nonneg _) pair_nonneg)

theorem independent_site_calibration {S : Type} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (hn : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (sites : List (Cuts → ℝ))
    (laws : ∀ w ∈ sites, (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1) (h : ℕ) :
    tail (sites.map (siteWrong π)) h ≤ tail (List.replicate sites.length (bound π)) h := by
  rw [← List.length_map (f := siteWrong π)]
  apply bernoulli_tail_dominated
  · exact bound_nonneg π hn hs
  · linarith [bound_le_quarter π hn hs]
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    exact ⟨site_wrong_nonneg π hn hs w (laws w hw).1,
      site_wrong_le π hn hs w (laws w hw).1 (laws w hw).2⟩

end QuartetConfidence
