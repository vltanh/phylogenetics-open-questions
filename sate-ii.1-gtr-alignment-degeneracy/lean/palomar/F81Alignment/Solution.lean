module
public import F81Alignment.Main
@[expose] public section
noncomputable section

namespace F81AlignmentChallenge
open F81Alignment
variable {τ σ : Type} [Fintype σ] [DecidableEq σ]

theorem site_split_bound (π : Stationary σ) (c : τ → Option σ) (t : Tree τ)
    (ht : t.Valid) : siteLikelihood π c t ≤ splitBound π c t := by
  exact F81Alignment.site_split_bound π c t ht

theorem universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    (∀ i, row (split alphabet A) i = row A i) ∧
      likelihood π A t ≤ likelihood π (split alphabet A) u.zero := by
  exact F81Alignment.universal_domination π alphabet hn ha A t u ht hct hcu

theorem trimmed_universal_domination (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (A : Alignment τ σ) (t u : Tree τ) (ht : t.Valid)
    (hct : Covers t) (hcu : Covers u) :
    HasNoAllGapColumns (trim (split alphabet A)) ∧
      (∀ i, row (trim (split alphabet A)) i = row A i) ∧
      likelihood π A t ≤ likelihood π (trim (split alphabet A)) u.zero := by
  exact F81Alignment.trimmed_universal_domination π alphabet hn ha A t u ht hct hcu

theorem topology_bounds_iff (π : Stationary σ) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    IsLikelihoodBound π data t M ↔ IsLikelihoodBound π data u M := by
  exact F81Alignment.topology_bounds_iff π alphabet hn ha data t u ht hu M

theorem profiled_bounds_iff (frequencies : Set (Stationary σ)) (alphabet : List σ)
    (hn : alphabet.Nodup) (ha : ∀ a, a ∈ alphabet)
    (data : τ → List σ) (t u : Tree τ) (ht : Covers t) (hu : Covers u) (M : ℝ) :
    (∀ π ∈ frequencies, IsLikelihoodBound π data t M) ↔
      (∀ π ∈ frequencies, IsLikelihoodBound π data u M) := by
  exact F81Alignment.profiled_bounds_iff frequencies alphabet hn ha data t u ht hu M

end F81AlignmentChallenge
