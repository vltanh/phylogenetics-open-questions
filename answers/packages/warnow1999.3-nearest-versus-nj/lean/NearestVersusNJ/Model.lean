import Mathlib

open scoped BigOperators

namespace NearestVersusNJ

abbrev Distances (V : Type) := V → V → ℝ

def DistinctQuadruple {V : Type} (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def Displays {V : Type} (D : Distances V) (a b c d : V) : Prop :=
  D a b + D c d < D a c + D b d ∧ D a b + D c d < D a d + D b c

def SameTopology {V : Type} (D Y : Distances V) : Prop :=
  ∀ a b c d, DistinctQuadruple a b c d → (Displays D a b c d ↔ Displays Y a b c d)

def StrictMetric {V : Type} (Y : Distances V) : Prop :=
  (∀ i, Y i i = 0) ∧ (∀ i j, Y i j = Y j i) ∧
  (∀ i j, i ≠ j → 0 < Y i j) ∧
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → Y i k < Y i j + Y j k)

noncomputable def error {V : Type} (D Y : Distances V) : ℝ :=
  sSup (Set.range fun ij : V × V => |D ij.1 ij.2 - Y ij.1 ij.2|)

section Trees

variable {V : Type} [Fintype V] [DecidableEq V]

def Compatible (A B : Finset V) : Prop :=
  A ∩ B = ∅ ∨ A \ B = ∅ ∨ B \ A = ∅ ∨ (A ∪ B)ᶜ = ∅

def Internal (A : Finset V) : Prop :=
  2 ≤ A.card ∧ 2 ≤ (Aᶜ).card

structure WeightedSplits (V : Type) [Fintype V] [DecidableEq V] where
  splits : Finset (Finset V)
  weight : Finset V → ℝ
  proper : ∀ S ∈ splits, S.Nonempty ∧ S ≠ Finset.univ
  noComplements : ∀ S ∈ splits, Sᶜ ∉ splits
  compatible : ∀ S ∈ splits, ∀ R ∈ splits, Compatible S R
  terminals : ∀ i : V, {i} ∈ splits ∨ ({i} : Finset V)ᶜ ∈ splits
  nonneg : ∀ S ∈ splits, 0 ≤ weight S

def WeightedSplits.distance (T : WeightedSplits V) : Distances V :=
  fun i j => ∑ S ∈ T.splits, if (i ∈ S ↔ j ∈ S) then 0 else T.weight S

def WeightedSplits.positive (T : WeightedSplits V) : Prop :=
  ∀ S ∈ T.splits, 0 < T.weight S

noncomputable def WeightedSplits.binary (T : WeightedSplits V) : Prop := by
  classical
  exact (T.splits.filter Internal).card = Fintype.card V - 3

def WeightedSplits.pendant (T : WeightedSplits V) (a : V) : ℝ :=
  ∑ S ∈ T.splits, if S = ({a} : Finset V) ∨ S = ({a} : Finset V)ᶜ then T.weight S else 0

def TrueModel (T : WeightedSplits V) (x : ℝ) : Prop :=
  0 < x ∧ T.positive ∧ T.binary ∧
  (∀ S ∈ T.splits, Internal S → x ≤ T.weight S) ∧
  (∃ S ∈ T.splits, Internal S ∧ T.weight S = x)

/-- For c ≥ 1, the fit error is at most c times the infimum over all tree metrics. -/
def Approximation (Y : Distances V) (c : ℝ) (T : WeightedSplits V) : Prop :=
  ∀ B : WeightedSplits V, error Y T.distance ≤ c * error Y B.distance

end Trees

section Pivot

variable {V : Type} [DecidableEq V]

def level (Y : Distances V) (a i j : V) : ℝ := Y i j - Y a i - Y a j

abbrev Nonpivot (a : V) := {i : V // i ≠ a}

noncomputable def bottleneck (Y : Distances V) (a i j : V) : ℝ :=
  if hi : i ≠ a then
    if hj : j ≠ a then
      if i = j then 0 else
        sInf {t : ℝ | Relation.ReflTransGen
          (fun u v : Nonpivot a => u ≠ v ∧ level Y a u.val v.val ≤ t) ⟨i, hi⟩ ⟨j, hj⟩}
    else 0
  else 0

noncomputable def pivotError (Y : Distances V) (a : V) : ℝ :=
  sSup (Set.range fun ij : V × V =>
    if ij.1 = a ∨ ij.2 = a ∨ ij.1 = ij.2 then 0
    else level Y a ij.1 ij.2 - bottleneck Y a ij.1 ij.2) / 2

noncomputable def pivotFit (Y : Distances V) (a : V) : Distances V :=
  fun i j =>
    if i = a ∨ j = a ∨ i = j then Y i j
    else min 0 (bottleneck Y a i j + pivotError Y a) + Y a i + Y a j

def SamePivotTriples (D U : Distances V) (a : V) : Prop :=
  ∀ i j k, DistinctQuadruple a i j k →
    (level D a i j < level D a i k ∧ level D a i j < level D a j k ↔
      U i j < U i k ∧ U i j < U j k)

end Pivot

def spin {V : Type} (s : V → Bool) (i : V) : ℝ := if s i then 1 else -1

noncomputable def empiricalCorrelation {V : Type} {L : ℕ}
    (sites : Fin L → V → Bool) (i j : V) : ℝ :=
  (∑ t, spin (sites t) i * spin (sites t) j) / L

noncomputable def empiricalDistance {V : Type} {L : ℕ}
    (sites : Fin L → V → Bool) (i j : V) : ℝ :=
  - Real.log (empiricalCorrelation sites i j)

end NearestVersusNJ
