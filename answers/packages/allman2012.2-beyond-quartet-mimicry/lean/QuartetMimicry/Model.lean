module

public import Mathlib

noncomputable section
open scoped Classical

public section

namespace QuartetMimicry

open scoped BigOperators

abbrev LeafSet (n : ℕ) := Finset (Fin n)
abbrev Splits (n : ℕ) := Finset (LeafSet n)

variable {n : ℕ}

def compatible (A B : LeafSet n) : Prop :=
  A ∩ B = ∅ ∨ A \ B = ∅ ∨ B \ A = ∅ ∨ (Finset.univ \ A) \ B = ∅

def Resolved (splits : Splits n) : Prop :=
  splits.card = n - 3 ∧
  (∀ A ∈ splits, 2 ≤ A.card ∧ A.card + 2 ≤ n ∧ Finset.univ \ A ∉ splits) ∧
  ∀ A ∈ splits, ∀ B ∈ splits, compatible A B

noncomputable def centralMoment (p : ℝ) (j : ℕ) : ℝ :=
  (1 - p) * (-p) ^ j + p * (1 - p) ^ j

noncomputable def monomial (x : Fin n → ℝ) (A : LeafSet n) : ℝ :=
  ∏ i ∈ A, x i

noncomputable def cutBlocks (cuts : Splits n) : Splits n := by
  classical
  exact Finset.univ.image (fun i : Fin n =>
    Finset.univ.filter (fun j => ∀ C ∈ cuts, i ∈ C ↔ j ∈ C))

noncomputable def internalMoment (p : ℝ) (splits : Splits n)
    (u : LeafSet n → ℝ) (A : LeafSet n) : ℝ :=
  ∑ cuts ∈ splits.powerset,
    (∏ C ∈ cuts, (1 - u C)) * (∏ C ∈ splits \ cuts, u C) *
    ∏ B ∈ cutBlocks cuts, centralMoment p (A ∩ B).card

noncomputable def siteMoment (p : ℝ) (splits : Splits n)
    (u : LeafSet n → ℝ) (x : Fin n → ℝ) (A : LeafSet n) : ℝ :=
  internalMoment p splits u A * monomial x A

noncomputable def patternMass (p : ℝ) (moment : LeafSet n → ℝ)
    (pattern : Fin n → Bool) : ℝ :=
  ∑ A : LeafSet n, moment A *
    ∏ i : Fin n, if i ∈ A then (if pattern i then 1 else -1)
                else (if pattern i then p else 1 - p)

def PositiveMixture {m : ℕ} (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ) : Prop :=
  (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∀ j i, 0 < x j i ∧ x j i < 1

noncomputable def mixedMoment {m : ℕ} (p : ℝ) (splits : Splits n)
    (u : LeafSet n → ℝ) (w : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (A : LeafSet n) : ℝ :=
  ∑ j, w j * siteMoment p splits u (x j) A

noncomputable def vertex (lo hi : Fin n → ℝ) (J : LeafSet n) (i : Fin n) : ℝ :=
  if i ∈ J then hi i else lo i

noncomputable def gridWeight (lo hi : Fin n → ℝ) (z : LeafSet n → ℝ)
    (J : LeafSet n) : ℝ :=
  ∑ A : LeafSet n, z A *
    (∏ i ∈ A, (if i ∈ J then 1 else -1) / (hi i - lo i)) *
    ∏ i ∈ Finset.univ \ A, (if i ∈ J then -lo i else hi i) / (hi i - lo i)

noncomputable def signMoment (splits : Splits n) (u : LeafSet n → ℝ)
    (x : Fin n → ℝ) (A : LeafSet n) : ℝ :=
  if Even A.card then monomial x A * ∏ C ∈ splits.filter (fun C => Odd (A ∩ C).card), u C
  else 0

noncomputable def seedWeight (i : Fin 2) : ℝ :=
  if i.val = 0 then 5117 / 64112 else 58995 / 64112

noncomputable def seedPendant (i : Fin 2) : Fin 4 → ℝ :=
  if i.val = 0 then fun _ => 1 / 6 else ![5 / 6, 1 / 15, 1 / 3, 1 / 4]

noncomputable def seedInternal (i : Fin 2) : ℝ :=
  if i.val = 0 then 38 / 43 else 430 / 437

def seedSource : Splits 4 := {{0, 1}}

def seedTarget : Splits 4 := {{0, 2}}

noncomputable def seedMixed (A : LeafSet 4) : ℝ :=
  ∑ i : Fin 2, seedWeight i *
    signMoment seedSource (fun _ => seedInternal i) (seedPendant i) A

noncomputable def seedTargetPendant : Fin 4 → ℝ :=
  ![Real.sqrt (seedMixed {0, 2} * seedMixed {0, 1} / seedMixed {1, 2}),
    Real.sqrt (seedMixed {1, 3} * seedMixed {0, 1} / seedMixed {0, 3}),
    Real.sqrt (seedMixed {0, 2} * seedMixed {1, 2} / seedMixed {0, 1}),
    Real.sqrt (seedMixed {1, 3} * seedMixed {0, 3} / seedMixed {0, 1})]

noncomputable def seedTargetInternal : ℝ :=
  Real.sqrt (seedMixed {0, 1} * seedMixed {2, 3} / (seedMixed {0, 2} * seedMixed {1, 3}))

def joinedSource : Splits 6 := {{0, 1}, {0, 1, 2}, {3, 4}}

def joinedTarget : Splits 6 := {{0, 2}, {0, 1, 2}, {3, 5}}

end QuartetMimicry
