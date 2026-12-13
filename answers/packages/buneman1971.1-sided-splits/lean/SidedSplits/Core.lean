import Mathlib

open scoped BigOperators

namespace SidedSplits

open Classical

abbrev Dissimilarity (X : Type) := X → X → ℝ

variable {X : Type} [DecidableEq X]

def IsDissimilarity (D : Dissimilarity X) : Prop :=
  (∀ x y, 0 ≤ D x y) ∧ (∀ x, D x x = 0) ∧ (∀ x y, D x y = D y x)

def ProperSide (ground A : Finset X) : Prop :=
  A ⊆ ground ∧ A.Nonempty ∧ (ground \ A).Nonempty

noncomputable def contrast (D : Dissimilarity X) (t : ℝ) (a b c d : X) : ℝ :=
  (1 + t) / 2 * (D a c - D a b) + (1 - t) / 2 * (D b d - D c d)

noncomputable def score (ground : Finset X) (D : Dissimilarity X)
    (t : ℝ) (A : Finset X) : ℝ :=
  sInf {r | ∃ a b c d, a ∈ A ∧ b ∈ A ∧ c ∈ ground \ A ∧ d ∈ ground \ A ∧
    r = contrast D t a b c d}

noncomputable def sideWeight (ground : Finset X) (D : Dissimilarity X)
    (t : ℝ) (A : Finset X) : ℝ :=
  if ProperSide ground A then max 0 (score ground D t A) else 0

def Crosses (ground A C : Finset X) : Prop :=
  (A ∩ C).Nonempty ∧ (A \ C).Nonempty ∧ (C \ A).Nonempty ∧
    (ground \ (A ∪ C)).Nonempty

def StrictBall (ground : Finset X) (D : Dissimilarity X) (A : Finset X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ ground \ A, D a b < D a c

noncomputable def bunemanScore (ground : Finset X) (D : Dissimilarity X)
    (A : Finset X) : ℝ :=
  sInf {r | ∃ a b c d, a ∈ A ∧ b ∈ A ∧ c ∈ ground \ A ∧ d ∈ ground \ A ∧
    r = (D a c + D b d - D a b - D c d) / 2}


noncomputable def globalGap (ground : Finset X) (D : Dissimilarity X) (A : Finset X) : ℝ :=
  (sInf {r | ∃ a ∈ A, ∃ c ∈ ground \ A, r = D a c}) -
    (sSup {r | ∃ a ∈ A, ∃ b ∈ A, r = D a b})

noncomputable def gapWeight (ground : Finset X) (D : Dissimilarity X)
    (t : ℝ) (A : Finset X) : ℝ :=
  if ProperSide ground A then
    max 0 ((1 - t) * score ground D 0 A + t * globalGap ground D A)
  else 0

/-- Global-gap variant, preserving all crossing constraints and the strict gap test. -/
theorem global_gap_compatibility (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (A C : Finset X)
    (hA : 0 < gapWeight ground D t A) (hC : 0 < gapWeight ground D t C) :
    ¬ Crosses ground A C := by
  sorry

/-- Theorem 1, positive orientations cannot cross. -/
theorem positive_compatible (ground : Finset X) (D : Dissimilarity X) (t : ℝ)
    (A C : Finset X) (hA : 0 < sideWeight ground D t A)
    (hC : 0 < sideWeight ground D t C) : ¬ Crosses ground A C := by
  sorry

/-- Theorem 1, the ordinary index and agreement of the two orientations. -/
theorem symmetric_score (ground : Finset X) (D : Dissimilarity X)
    (hD : IsDissimilarity D) (A : Finset X) (hA : ProperSide ground A) :
    score ground D 0 A = bunemanScore ground D A ∧
    score ground D 0 A = score ground D 0 (ground \ A) := by
  sorry

/-- Theorem 1, one-sided scores and the laminarity of their positive supports. -/
theorem one_sided_score (ground : Finset X) (D : Dissimilarity X)
    (A C : Finset X) (hA : ProperSide ground A) (hC : ProperSide ground C) :
    (0 < sideWeight ground D 1 A ↔ StrictBall ground D A) ∧
    (StrictBall ground D A → StrictBall ground D C →
      (A ∩ C).Nonempty → A ⊆ C ∨ C ⊆ A) := by
  sorry

section Reconstruction

variable [Fintype X] [Nonempty X]

noncomputable def totalAt (w : Finset X → ℝ) (x : X) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset X).powerset, if x ∈ A then w A else 0

noncomputable def sharedAt (w : Finset X → ℝ) (x y : X) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset X).powerset, if x ∈ A ∧ y ∈ A then w A else 0

noncomputable def height (w : Finset X → ℝ) : ℝ :=
  sSup (Set.range (totalAt w))

noncomputable def reconstructionUsing (w : Finset X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  if x = y then 0 else
    (1 - t) / 2 * (totalAt w x + totalAt w y) + t * height w - sharedAt w x y

noncomputable def reconstruction (D : Dissimilarity X) (t : ℝ) : Dissimilarity X :=
  reconstructionUsing (sideWeight Finset.univ D t) t

noncomputable def gapReconstruction (D : Dissimilarity X) (t : ℝ) : Dissimilarity X :=
  reconstructionUsing (gapWeight Finset.univ D t) t

noncomputable def cut (A : Finset X) (x y : X) : ℝ :=
  if (x ∈ A ∧ y ∉ A) ∨ (x ∉ A ∧ y ∈ A) then 1 else 0

def CompatibleSplitPseudometric (D : Dissimilarity X) : Prop :=
  ∃ w : Finset X → ℝ,
    (∀ A, 0 ≤ w A ∧ (0 < w A → ProperSide Finset.univ A)) ∧
    (∀ A C, 0 < w A → 0 < w C → ¬ Crosses Finset.univ A C) ∧
    ∀ x y, D x y = ∑ A ∈ (Finset.univ : Finset X).powerset, w A * cut A x y

def FourPoint (D : Dissimilarity X) : Prop :=
  ∀ a b c d, D a b + D c d ≤ max (D a c + D b d) (D a d + D b c)

def Ultra (D : Dissimilarity X) : Prop :=
  ∀ a b c, D a b ≤ max (D a c) (D b c)

noncomputable def bunemanReconstruction (D : Dissimilarity X) (x y : X) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset X).powerset,
    if ProperSide Finset.univ A then max 0 (bunemanScore Finset.univ D A) / 2 * cut A x y
    else 0

/-- Theorem 2, additive-tree output at every parameter. -/
theorem compatible_reconstruction (D : Dissimilarity X) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    CompatibleSplitPseudometric (reconstruction D t) := by
  sorry

/-- Theorem 2, continuity in the parameter and the input dissimilarity. -/
theorem reconstruction_continuous :
    Continuous (fun p : ℝ × Dissimilarity X => reconstruction p.2 p.1) := by
  sorry

/-- Theorem 2, the original reconstruction and its four-point fixed points. -/
theorem symmetric_endpoint (D : Dissimilarity X) (hD : IsDissimilarity D) :
    reconstruction D 0 = bunemanReconstruction D ∧
    (reconstruction D 0 = D ↔ FourPoint D) := by
  sorry

/-- Theorem 2, the ultrametric retraction and its exact fixed points. -/
theorem ultrametric_endpoint (D : Dissimilarity X) (hD : IsDissimilarity D) :
    IsDissimilarity (reconstruction D 1) ∧ Ultra (reconstruction D 1) ∧
    (reconstruction D 1 = D ↔ Ultra D) := by
  sorry


/-- Global-gap variant, with the same endpoint fixed-point characterizations. -/
theorem global_gap_endpoints (D : Dissimilarity X) (hD : IsDissimilarity D) :
    (∀ A : Finset X, ProperSide Finset.univ A →
      (0 < gapWeight Finset.univ D 1 A ↔ 0 < globalGap Finset.univ D A)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → CompatibleSplitPseudometric (gapReconstruction D t)) ∧
    gapReconstruction D 0 = reconstruction D 0 ∧
    IsDissimilarity (gapReconstruction D 1) ∧ Ultra (gapReconstruction D 1) ∧
    (gapReconstruction D 1 = D ↔ Ultra D) := by
  sorry

end Reconstruction

noncomputable def weightedStar (x y : Fin 4) : ℝ :=
  if x = y then 0 else
    (![1, 1, 3, 3] : Fin 4 → ℝ) x + (![1, 1, 3, 3] : Fin 4 → ℝ) y

/-- Proposition 3, the new internal split from a weighted star. -/
theorem weighted_star_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score Finset.univ weightedStar t ({0, 1} : Finset (Fin 4)) = 2 * t ∧
    score Finset.univ weightedStar t ({2, 3} : Finset (Fin 4)) = -2 * t := by
  sorry

noncomputable def equilateral (x y : Fin 3) : ℝ := if x = y then 0 else 1

/-- Proposition 3, overlap of two positive sides for every t < 1. -/
theorem overlapping_sides_example (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    sideWeight Finset.univ equilateral t ({0, 1} : Finset (Fin 3)) = (1 - t) / 2 ∧
    sideWeight Finset.univ equilateral t ({0, 2} : Finset (Fin 3)) = (1 - t) / 2 := by
  sorry

/-- Positivity intervals for the parameter, after Proposition 3. -/
theorem positive_parameters (ground : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t u v : ℝ) (htu : t ≤ u) (huv : u ≤ v)
    (ht : 0 < sideWeight ground D t A) (hv : 0 < sideWeight ground D v A) :
    0 < sideWeight ground D u A := by
  sorry

/-- Score stability estimate, after Proposition 3. -/
theorem score_stable (ground : Finset X) (D E : Dissimilarity X)
    (A : Finset X) (t e : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (he : 0 ≤ e)
    (hbound : ∀ x ∈ ground, ∀ y ∈ ground, |D x y - E x y| ≤ e) :
    |sideWeight ground D t A - sideWeight ground E t A| ≤ 2 * e := by
  sorry

/-- Theorem 4, every positive restriction is found by staged insertion. -/
theorem positive_restricts (ground small : Finset X) (D : Dissimilarity X)
    (A : Finset X) (t : ℝ) (hsubset : small ⊆ ground)
    (hsmall : ProperSide small (A ∩ small)) (hpositive : 0 < sideWeight ground D t A) :
    0 < sideWeight small D t (A ∩ small) := by
  sorry

noncomputable def leftTable (D : Dissimilarity X) (A : Finset X) (b c : X) : ℝ :=
  sInf {r | ∃ a ∈ A, r = D a c - D a b}

noncomputable def rightTable (D : Dissimilarity X) (B : Finset X) (b c : X) : ℝ :=
  sInf {r | ∃ d ∈ B, r = D b d - D c d}

/-- Theorem 4, the two independent array minima compute the exact score. -/
theorem separated_score (ground : Finset X) (D : Dissimilarity X) (A : Finset X)
    (hA : ProperSide ground A) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    score ground D t A = sInf {r | ∃ b ∈ A, ∃ c ∈ ground \ A,
      r = (1 + t) / 2 * leftTable D A b c +
          (1 - t) / 2 * rightTable D (ground \ A) b c} := by
  sorry

/-- Theorem 4, adding a taxon updates the two minimum tables. -/
theorem table_updates (D : Dissimilarity X) (A B : Finset X) (x b c : X)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    leftTable D (insert x A) b c = min (leftTable D A b c) (D x c - D x b) ∧
    rightTable D (insert x B) b c = min (rightTable D B b c) (D b x - D c x) := by
  sorry

end SidedSplits
