module

public import Mathlib

@[expose] public section

namespace LocalAlignmentRegionsChallenge

abbrev Letter (k : ℕ) := Option (Fin k)
abbrev Scores (k : ℕ) := Letter k → Letter k → ℝ

inductive Step (k : ℕ) where
  | paired (a b : Letter k)
  | delete (a : Letter k)
  | insert (b : Letter k)

abbrev Alignment (k : ℕ) := List (Step k)

def leftPart {k : ℕ} : Step k → Option (Letter k)
  | .paired a _ => some a
  | .delete a => some a
  | .insert _ => none

def rightPart {k : ℕ} : Step k → Option (Letter k)
  | .paired _ b => some b
  | .delete _ => none
  | .insert b => some b

def IsLocal {k : ℕ} (x y : List (Letter k)) (path : Alignment k) : Prop :=
  ∃ (px sx py sy : List (Letter k)),
    x = px ++ path.filterMap leftPart ++ sx ∧
    y = py ++ path.filterMap rightPart ++ sy

def pairs (k : ℕ) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter fun j => decide (i ≤ j)).map fun j => (i, j)

def withMarkers {k : ℕ} (xs : List (Fin k)) : List (Letter k) :=
  none :: xs.flatMap (fun a => [some a, none])

def leftWord (k : ℕ) : List (Letter k) := withMarkers ((pairs k).map Prod.fst)

def rightWord (k : ℕ) : List (Letter k) := withMarkers ((pairs k).map Prod.snd)

noncomputable def value {k : ℕ} (s : Scores k) (path : Alignment k) : ℝ :=
  (path.map fun step => match step with
    | .paired a b => s a b
    | .delete _ | .insert _ => -1).sum

def Optimal {k : ℕ} (s : Scores k) (path : Alignment k) : Prop :=
  IsLocal (leftWord k) (rightWord k) path ∧
  ∀ other, IsLocal (leftWord k) (rightWord k) other → value s other ≤ value s path

def pairCount {k : ℕ} (path : Alignment k) (a b : Letter k) : ℕ :=
  (path.filter (fun step => match step with
    | .paired x y => decide ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
    | _ => false)).length

def gapCount {k : ℕ} (path : Alignment k) : ℕ :=
  (path.filter (fun step => match step with
    | .paired _ _ => false
    | _ => true)).length

def SameSummary {k : ℕ} (a b : Alignment k) : Prop :=
  gapCount a = gapCount b ∧ ∀ i j, pairCount a i j = pairCount b i j

def AnchorScores {k : ℕ} (s : Scores k) : Prop :=
  (∀ a b, s a b = s b a) ∧
  2 * ((pairs k).length : ℝ) < s none none ∧
  (∀ a b, a ≠ none ∨ b ≠ none → s a b ≤ 0)

noncomputable def compactScore {k : ℕ} (s : Scores k) : ℝ :=
  (((pairs k).length + 1 : ℕ) : ℝ) * s none none +
    ((pairs k).map fun ab => max (s (some ab.1) (some ab.2)) (-2)).sum

/-- Strict inequalities in the space of symmetric matrices specify an open region. -/
def ScoreCell {k : ℕ} (S : Finset (Fin k × Fin k)) (s : Scores k) : Prop :=
  (∀ a b, s a b = s b a) ∧
  2 * ((pairs k).length : ℝ) < s none none ∧
  (∀ a b, a ≠ none ∨ b ≠ none → s a b < 0) ∧
  (∀ i j, i ≤ j →
    if (i, j) ∈ S then -2 < s (some i) (some j) else s (some i) (some j) < -2)

def Selects {k : ℕ} (S : Finset (Fin k × Fin k)) (path : Alignment k) : Prop :=
  ∀ i j, i ≤ j → pairCount path (some i) (some j) = if (i, j) ∈ S then 1 else 0

abbrev Summary (k : ℕ) := (Letter k → Letter k → ℕ) × ℕ

def summary {k : ℕ} (path : Alignment k) : Summary k :=
  (pairCount path, gapCount path)


/-- Theorem 1, value and markers. Every optimum pairs all marker occurrences. -/
theorem compact_formula {k : ℕ} (hk : 1 ≤ k) (s : Scores k) (h : AnchorScores s) :
    (∃ path, Optimal s path) ∧
    (∀ path, Optimal s path →
      value s path = compactScore s ∧ pairCount path none none = (pairs k).length + 1) := by
  sorry

/-- Theorem 1, uniqueness and all subsets. Distinct subsets give different summaries. -/
theorem every_subset_has_cell {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k × Fin k))
    (ordered : ∀ p ∈ S, p.1 ≤ p.2) :
    (∃ s, ScoreCell S s) ∧
    ∀ s, ScoreCell S s →
      ∃ path, Optimal s path ∧ Selects S path ∧
        ∀ other, Optimal s other → SameSummary path other := by
  sorry

/-- The number of independently toggled pairs and the two input lengths. -/
theorem input_lengths (k : ℕ) :
    (pairs k).length = k * (k + 1) / 2 ∧
    (leftWord k).length = 2 * (pairs k).length + 1 ∧
    (rightWord k).length = 2 * (pairs k).length + 1 := by
  sorry

/-- Theorem 1, count. An explicit listing needs at least one distinct summary per cell. -/
theorem many_cells (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : Fin (2 ^ (k * (k + 1) / 2)) → Summary k,
      Function.Injective f ∧ ∀ h,
        ∃ S : Finset (Fin k × Fin k), (∀ p ∈ S, p.1 ≤ p.2) ∧
          (∃ s, ScoreCell S s) ∧
          (∀ s, ScoreCell S s →
            (∃ path, Optimal s path) ∧
            (∀ path, Optimal s path → summary path = f h)) := by
  sorry

end LocalAlignmentRegionsChallenge
