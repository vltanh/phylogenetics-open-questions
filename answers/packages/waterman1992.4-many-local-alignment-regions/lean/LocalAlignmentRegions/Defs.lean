module
public import Mathlib
@[expose] public noncomputable section

namespace LocalAlignmentRegions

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

def value {k : ℕ} (s : Scores k) (path : Alignment k) : ℝ :=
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

def compactScore {k : ℕ} (s : Scores k) : ℝ :=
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

open scoped Classical

section Paths

variable {V E : Type}

inductive Walk (src dst : E → V) : V → V → List E → Prop
  | nil (v) : Walk src dst v v []
  | cons (e : E) {v : V} {es : List E} :
      Walk src dst (dst e) v es → Walk src dst (src e) v (e :: es)

def weight (w : E → ℝ) (p : List E) := (p.map w).sum

def Uses (active : E → Prop) (p : List E) := ∀ e ∈ p, active e

def Exact (paths : Finset (List E)) (w : E → ℝ) (active : E → Prop) :=
  ∀ p ∈ paths, (∀ q ∈ paths, weight w q ≤ weight w p) ↔ Uses active p

def Certificate (src dst : E → V) (w : E → ℝ) (active : E → Prop) (h : V → ℝ) :=
  ∀ e, if active e then h (dst e) = h (src e) + w e
    else h (src e) + w e < h (dst e)

end Paths

end LocalAlignmentRegions
