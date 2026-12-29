import SidedSplits.Core

open scoped BigOperators
open SidedSplits

namespace SidedSplitsChallenge

open Classical

variable {X : Type} [DecidableEq X]

theorem global_gap_compatibility (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A C : Finset X)
    (hA : 0 < gapWeight ground D t A) (hC : 0 < gapWeight ground D t C) :
    ¬ Crosses ground A C := by
  exact SidedSplits.global_gap_compatibility ground D t ht0 ht1 A C hA hC

theorem positive_compatible (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (A C : Finset X) (hA : 0 < sideWeight ground D t A)
    (hC : 0 < sideWeight ground D t C) : ¬ Crosses ground A C := by
  exact SidedSplits.positive_compatible ground D t A C hA hC

theorem symmetric_score (ground : Finset X) (D : Dissimilarity X)
    (hD : IsDissimilarity D) (A : Finset X) (hA : ProperSide ground A) :
    score ground D 0 A = bunemanScore ground D A ∧
    score ground D 0 A = score ground D 0 (ground \ A) := by
  exact SidedSplits.symmetric_score ground D hD A hA

theorem one_sided_score (ground : Finset X) (D : Dissimilarity X)
    (A C : Finset X) (hA : ProperSide ground A) (hC : ProperSide ground C) :
    (0 < sideWeight ground D 1 A ↔ StrictBall ground D A) ∧
    (StrictBall ground D A → StrictBall ground D C →
      (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A) := by
  exact SidedSplits.one_sided_score ground D A C hA hC

section Reconstruction

variable [Fintype X] [Nonempty X]

theorem compatible_reconstruction (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CompatibleSplitPseudometric (reconstruction D t) := by
  exact SidedSplits.compatible_reconstruction D t ht0 ht1

theorem reconstruction_continuous :
    Continuous (fun p : ℝ × Dissimilarity X => reconstruction p.2 p.1) := by
  exact SidedSplits.reconstruction_continuous (X := X)

theorem symmetric_endpoint (D : Dissimilarity X) (hD : IsDissimilarity D) :
    reconstruction D 0 = bunemanReconstruction D ∧
    (reconstruction D 0 = D ↔ FourPoint D) := by
  exact SidedSplits.symmetric_endpoint D hD

theorem ultrametric_endpoint (D : Dissimilarity X) (hD : IsDissimilarity D) :
    IsDissimilarity (reconstruction D 1) ∧ Ultra (reconstruction D 1) ∧
    (reconstruction D 1 = D ↔ Ultra D) := by
  exact SidedSplits.ultrametric_endpoint D hD

theorem global_gap_endpoints (D : Dissimilarity X) (hD : IsDissimilarity D) :
    (∀ A : Finset X, ProperSide Finset.univ A →
      (0 < gapWeight Finset.univ D 1 A ↔ 0 < globalGap Finset.univ D A)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → CompatibleSplitPseudometric (gapReconstruction D t)) ∧
    gapReconstruction D 0 = reconstruction D 0 ∧
    IsDissimilarity (gapReconstruction D 1) ∧ Ultra (gapReconstruction D 1) ∧
    (gapReconstruction D 1 = D ↔ Ultra D) := by
  exact SidedSplits.global_gap_endpoints D hD

end Reconstruction

theorem weighted_star_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score Finset.univ weightedStar t ({0, 1} : Finset (Fin 4)) = 2 * t ∧
    score Finset.univ weightedStar t ({2, 3} : Finset (Fin 4)) = -2 * t := by
  exact SidedSplits.weighted_star_example t ht0 ht1

theorem overlapping_sides_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sideWeight Finset.univ equilateral t ({0, 1} : Finset (Fin 3)) = (1 - t) / 2 ∧
    sideWeight Finset.univ equilateral t ({0, 2} : Finset (Fin 3)) = (1 - t) / 2 := by
  exact SidedSplits.overlapping_sides_example t ht0 ht1

theorem positive_parameters (ground : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t u v : ℝ) (htu : t ≤ u) (huv : u ≤ v)
    (ht : 0 < sideWeight ground D t A) (hv : 0 < sideWeight ground D v A) :
    0 < sideWeight ground D u A := by
  exact SidedSplits.positive_parameters ground D A t u v htu huv ht hv

theorem score_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (t e : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |sideWeight ground D t A - sideWeight ground E t A| ≤ 2 * e := by
  exact SidedSplits.score_stable ground D E A t e ht0 ht1 he hbound

theorem positive_restricts (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) (hpositive : 0 < sideWeight ground D t A) :
    0 < sideWeight small D t (A ∩ small) := by
  exact SidedSplits.positive_restricts ground small D A t hsubset hsmall hpositive

theorem separated_score (ground : Finset X) (D : Dissimilarity X) (A : Finset X)
    (hA : ProperSide ground A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score ground D t A = sInf {r | ∃ b ∈ A, ∃ c ∈ ground \ A,
      r = (1 + t) / 2 * leftTable D A b c +
          (1 - t) / 2 * rightTable D (ground \ A) b c} := by
  exact SidedSplits.separated_score ground D A hA t ht0 ht1

theorem table_updates (D : Dissimilarity X) (A B : Finset X) (x b c : X)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    leftTable D (insert x A) b c = min (leftTable D A b c) (D x c - D x b) ∧
    rightTable D (insert x B) b c = min (rightTable D B b c) (D b x - D c x) := by
  exact SidedSplits.table_updates D A B x b c hA hB

end SidedSplitsChallenge
