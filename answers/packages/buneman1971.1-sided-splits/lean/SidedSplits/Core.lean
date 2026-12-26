module
public import Mathlib

@[expose] public noncomputable section

namespace SidedSplits

open scoped Classical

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

end Reconstruction

noncomputable def weightedStar (x y : Fin 4) : ℝ :=
  if x = y then 0 else
    (![1, 1, 3, 3] : Fin 4 → ℝ) x + (![1, 1, 3, 3] : Fin 4 → ℝ) y

noncomputable def equilateral (x y : Fin 3) : ℝ := if x = y then 0 else 1

noncomputable def leftTable (D : Dissimilarity X) (A : Finset X) (b c : X) : ℝ :=
  sInf {r | ∃ a ∈ A, r = D a c - D a b}

noncomputable def rightTable (D : Dissimilarity X) (B : Finset X) (b c : X) : ℝ :=
  sInf {r | ∃ d ∈ B, r = D b d - D c d}

end SidedSplits
