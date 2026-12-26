module
public import SidedSplits.Switch
public section

namespace SidedSplitsChallenge
open SidedSplits Finset
open scoped Classical
variable {X : Type} [DecidableEq X]

theorem global_gap_compatibility (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A C : Finset X)
    (hA : 0 < gapWeight ground D t A) (hC : 0 < gapWeight ground D t C) :
    ¬ Crosses ground A C :=
  SidedSplits.global_gap_compatibility ground D t ht0 ht1 A C hA hC

theorem positive_compatible (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (A C : Finset X) (hA : 0 < sideWeight ground D t A)
    (hC : 0 < sideWeight ground D t C) : ¬ Crosses ground A C :=
  SidedSplits.positive_compatible ground D t A C hA hC

theorem symmetric_score (ground : Finset X) (D : Dissimilarity X)
    (hD : IsDissimilarity D) (A : Finset X) (hA : ProperSide ground A) :
    score ground D 0 A = bunemanScore ground D A ∧
    score ground D 0 A = score ground D 0 (ground \ A) :=
  SidedSplits.symmetric_score ground D hD A hA

theorem one_sided_score (ground : Finset X) (D : Dissimilarity X)
    (A C : Finset X) (hA : ProperSide ground A) (hC : ProperSide ground C) :
    (0 < sideWeight ground D 1 A ↔ StrictBall ground D A) ∧
    (StrictBall ground D A → StrictBall ground D C →
      (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A) :=
  SidedSplits.one_sided_score ground D A C hA hC

theorem positive_parameters (ground : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t u v : ℝ) (htu : t ≤ u) (huv : u ≤ v)
    (ht : 0 < sideWeight ground D t A) (hv : 0 < sideWeight ground D v A) :
    0 < sideWeight ground D u A :=
  SidedSplits.positive_parameters ground D A t u v htu huv ht hv

theorem compatible_reconstruction [Fintype X] (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CompatibleSplitPseudometric (reconstruction D t) :=
  SidedSplits.compatible_reconstruction D t ht0 ht1

theorem intermediate [Fintype X] (D : Dissimilarity X) (hD : IsDissimilarity D) (t : ℝ)
    (ht : 0 < t) (lt : t < 1) :
    (reconstruction D t = D ↔ Ultra D ∧ Flat D) ∧
    (gapReconstruction D t = D ↔ Ultra D ∧ Flat D) :=
  SidedSplits.intermediate D hD t ht lt

theorem reconstruction_continuous [Fintype X] :
    Continuous (fun p : ℝ × Dissimilarity X => reconstruction p.2 p.1) :=
  SidedSplits.reconstruction_continuous

theorem gapReconstruction_continuous [Fintype X] :
    Continuous (fun p : ℝ × Dissimilarity X => gapReconstruction p.2 p.1) :=
  SidedSplits.gapReconstruction_continuous

theorem symmetric_endpoint [Fintype X] (D : Dissimilarity X) (hD : IsDissimilarity D) :
    reconstruction D 0 = bunemanReconstruction D ∧
    (reconstruction D 0 = D ↔ FourPoint D) :=
  SidedSplits.symmetric_endpoint D hD

theorem ultrametric_endpoint [Fintype X] (D : Dissimilarity X) (hD : IsDissimilarity D) :
    IsDissimilarity (reconstruction D 1) ∧ Ultra (reconstruction D 1) ∧
    (reconstruction D 1 = D ↔ Ultra D) :=
  SidedSplits.ultrametric_endpoint D hD

theorem global_gap_endpoints [Fintype X] (D : Dissimilarity X) (hD : IsDissimilarity D) :
    (∀ A : Finset X, ProperSide Finset.univ A →
      (0 < gapWeight Finset.univ D 1 A ↔ 0 < globalGap Finset.univ D A)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → CompatibleSplitPseudometric (gapReconstruction D t)) ∧
    gapReconstruction D 0 = reconstruction D 0 ∧
    IsDissimilarity (gapReconstruction D 1) ∧ Ultra (gapReconstruction D 1) ∧
    (gapReconstruction D 1 = D ↔ Ultra D) :=
  SidedSplits.global_gap_endpoints D hD

theorem weighted_star_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score Finset.univ weightedStar t ({0, 1} : Finset (Fin 4)) = 2 * t ∧
    score Finset.univ weightedStar t ({2, 3} : Finset (Fin 4)) = -2 * t :=
  SidedSplits.weighted_star_example t ht0 ht1

theorem overlapping_sides_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sideWeight Finset.univ equilateral t ({0, 1} : Finset (Fin 3)) = (1 - t) / 2 ∧
    sideWeight Finset.univ equilateral t ({0, 2} : Finset (Fin 3)) = (1 - t) / 2 :=
  SidedSplits.overlapping_sides_example t ht0 ht1

theorem score_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (t e : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |sideWeight ground D t A - sideWeight ground E t A| ≤ 2 * e :=
  SidedSplits.score_stable ground D E A t e ht0 ht1 he hbound

theorem gapWeight_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (t e : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |gapWeight ground D t A - gapWeight ground E t A| ≤ 2 * e :=
  SidedSplits.gapWeight_stable ground D E A t e ht0 ht1 he hbound

theorem positive_restricts (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) (hpositive : 0 < sideWeight ground D t A) :
    0 < sideWeight small D t (A ∩ small) :=
  SidedSplits.positive_restricts ground small D A t hsubset hsmall hpositive

theorem gapWeight_restrict (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) :
    gapWeight ground D t A ≤ gapWeight small D t (A ∩ small) :=
  SidedSplits.gapWeight_restrict ground small D A t ht0 ht1 hsubset hsmall

theorem separated_score (ground : Finset X) (D : Dissimilarity X) (A : Finset X)
    (hA : ProperSide ground A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score ground D t A = sInf {r | ∃ b ∈ A, ∃ c ∈ ground \ A,
      r = (1 + t) / 2 * leftTable D A b c +
          (1 - t) / 2 * rightTable D (ground \ A) b c} :=
  SidedSplits.separated_score ground D A hA t ht0 ht1

theorem table_updates (D : Dissimilarity X) (A B : Finset X) (x b c : X)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    leftTable D (insert x A) b c = min (leftTable D A b c) (D x c - D x b) ∧
    rightTable D (insert x B) b c = min (rightTable D B b c) (D b x - D c x) :=
  SidedSplits.table_updates D A B x b c hA hB

theorem prefix_iff [Fintype X] (f : X → ℝ) (A : Finset X) (hA : ProperSide univ A)
    (r : ℝ) (hr : 0 < r) :
    separated f A r ↔ ∃ z ∈ A, A = univ.filter (fun i => f i ≤ f z) ∧
      ∀ c ∉ A, f z + r ≤ f c :=
  SidedSplits.prefix_iff f A hA r hr

theorem gap_test [Fintype X] (f : X → ℝ) (A : Finset X) (hA : ProperSide univ A) (r : ℝ) :
    r ≤ minGap f A ↔ separated f A r :=
  SidedSplits.gap_test f A hA r

theorem gap_score [Fintype X] (D : Dissimilarity X) (t : ℝ) (A : Finset X)
    (hA : ProperSide univ A) (r : ℝ) :
    r ≤ score univ D t A ↔
      ∀ a ∈ A, ∀ d ∉ A, r ≤ minGap (radius D t a d) A :=
  SidedSplits.gap_score D t A hA r

theorem unanimous [Fintype X] (D : Dissimilarity X) (t : ℝ) (A : Finset X)
    (hA : ProperSide univ A) (r : ℝ) :
    r ≤ score univ D t A ↔
    (votes D t A r).card = A.card * (Fintype.card X - A.card) :=
  SidedSplits.unanimous D t A hA r

theorem sample_metric :
    IsDissimilarity sample ∧ (∀ i j, i ≠ j → 0 < sample i j) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → sample i j < sample i k + sample k j :=
  SidedSplits.sample_metric

theorem swing (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    score univ sample t {0,1} = min (4*t-1) (1-3*t) ∧
    score univ sample t {2,3} ≤ -1-4*t :=
  SidedSplits.swing t lo hi

theorem ends_differ :
    score univ sample 0 {0,2} = 1 ∧ score univ sample 1 {0,3} = 2 :=
  SidedSplits.ends_differ

theorem interior_support (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    (0 < sideWeight univ sample t {0,1} ↔ 1/4 < t ∧ t < 1/3) ∧
    sideWeight univ sample t {2,3} = 0 ∧
    sideWeight univ sample t {0,1} ≤ 1/7 ∧
    (sideWeight univ sample t {0,1} = 1/7 ↔ t = 2/7) :=
  SidedSplits.interior_support t lo hi

end SidedSplitsChallenge
