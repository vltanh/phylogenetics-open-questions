module
public import Mathlib

@[expose] public section

/-! Definitions for the finite ancestral allopolyploid prior. -/
namespace AlloppPrior
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-- Types of backwards events. An index chooses an unordered active pair or one active lineage. -/
inductive Event where
  | diploid (index : ℕ)
  | tetraploid (index : ℕ)
  | hybrid (index : ℕ)
  deriving DecidableEq, Repr

/-- An index is in the lexicographic list of unordered pairs, or in the active T list. -/
def legal (d t : ℕ) : Event → Prop
  | .diploid i => i < d.choose 2
  | .tetraploid i => i < t.choose 2
  | .hybrid i => i < t

def nextD (d : ℕ) : Event → ℕ
  | .diploid _ => d - 1
  | .tetraploid _ => d
  | .hybrid _ => d + 2

def nextT (t : ℕ) : Event → ℕ
  | .diploid _ => t
  | .tetraploid _ => t - 1
  | .hybrid _ => t - 1

/-- Complete finite event histories, without waiting times. -/
inductive ValidHistory : ℕ → ℕ → List Event → Prop where
  | stop : ValidHistory 1 0 []
  | step {d t : ℕ} {e : Event} {es : List Event} :
      1 ≤ d → legal d t e →
      ValidHistory (nextD d e) (nextT t e) es → ValidHistory d t (e :: es)

def hybridCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .hybrid _ => true | _ => false).length

def diploidCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .diploid _ => true | _ => false).length

def tetraploidCount (es : List Event) : ℕ :=
  (es.filter fun e => match e with | .tetraploid _ => true | _ => false).length

/-- The three unscaled per-choice rates are a, 2, and theta. -/
def totalRate (a theta : ℝ) (d t : ℕ) : ℝ :=
  a * (d.choose 2 : ℝ) + 2 * (t.choose 2 : ℝ) + theta * t

def eventRate (a theta : ℝ) : Event → ℝ
  | .diploid _ => a
  | .tetraploid _ => 2
  | .hybrid _ => theta

noncomputable def stepPGF (a theta z : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, d, t => if d = 1 ∧ t = 0 then 1 else 0
  | k + 1, d, t =>
      if d = 1 ∧ t = 0 then 1 else
      (∑ _i ∈ Finset.range (d.choose 2),
         a / totalRate a theta d t * stepPGF a theta z k (d - 1) t) +
      (∑ _i ∈ Finset.range (t.choose 2),
         2 / totalRate a theta d t * stepPGF a theta z k d (t - 1)) +
      (∑ _i ∈ Finset.range t,
         theta / totalRate a theta d t * z * stepPGF a theta z k (d + 2) (t - 1))

/-- Hybrid count PGF, including the empty-T case. -/
noncomputable def countPGF (theta z : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + theta * z) / ((n : ℝ) + theta) * countPGF theta z n

/-- Explicit finite enumeration of indexed chronological histories. -/
def histories : ℕ → ℕ → ℕ → List (List Event)
  | 0, d, t => if d = 1 ∧ t = 0 then [[]] else []
  | k + 1, d, t => if d = 1 ∧ t = 0 then [[]] else
      ((List.range (d.choose 2)).flatMap (fun i =>
        (histories k (d - 1) t).map (fun es => Event.diploid i :: es)) ++
      (List.range (t.choose 2)).flatMap (fun i =>
        (histories k d (t - 1)).map (fun es => Event.tetraploid i :: es))) ++
      (List.range t).flatMap (fun i =>
        (histories k (d + 2) (t - 1)).map (fun es => Event.hybrid i :: es))

/-- Product of actual indexed jump weights, with one z per hybrid. -/
noncomputable def pathFactor (a theta z : ℝ) : ℕ → ℕ → List Event → ℝ
  | _, _, [] => 1
  | d, t, e :: es =>
      (eventRate a theta e / totalRate a theta d t) *
      (match e with | .hybrid _ => z | _ => 1) *
      pathFactor a theta z (nextD d e) (nextT t e) es

noncomputable def pathCountWeight (a theta : ℝ) (d t h : ℕ) (es : List Event) : ℝ :=
  if hybridCount es = h then pathFactor a theta 1 d t es else 0

/-- Every event gets its actual state-dependent exponential clock. -/
def pathClocks (scale a theta : ℝ) : ℕ → ℕ → List Event → List ℝ
  | _, _, [] => []
  | d, t, e :: es => scale * totalRate a theta d t ::
      pathClocks scale a theta (nextD d e) (nextT t e) es

/-- The displayed continuous density on one indexed history and its gap coordinates. -/
noncomputable def pathDensity (scale a theta : ℝ) : ℕ → ℕ → List Event → List ℝ → ℝ
  | _, _, [], [] => 1
  | d, t, e :: es, x :: xs =>
      scale * eventRate a theta e * Real.exp (-(scale * totalRate a theta d t * x)) *
        pathDensity scale a theta (nextD d e) (nextT t e) es xs
  | _, _, _, _ => 0

/-- Exact count law, a triangular recurrence using O(t^2) arithmetic. -/
noncomputable def countMass (theta : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, h + 1 =>
      ((n : ℝ) * countMass theta n (h + 1) + theta * countMass theta n h) /
        ((n : ℝ) + theta)

def rising (theta : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ((n : ℝ) + theta) * rising theta n

/-- Count-specific sum over every finite indexed history (zero if more events than fuel). -/
noncomputable def stepMass (a theta : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0, d, t, h => if d = 1 ∧ t = 0 ∧ h = 0 then 1 else 0
  | k + 1, d, t, h =>
      if d = 1 ∧ t = 0 then (if h = 0 then 1 else 0) else
      (∑ _i ∈ Finset.range (d.choose 2),
         a / totalRate a theta d t * stepMass a theta k (d - 1) t h) +
      (∑ _i ∈ Finset.range (t.choose 2),
         2 / totalRate a theta d t * stepMass a theta k d (t - 1) h) +
      (∑ _i ∈ Finset.range t,
         theta / totalRate a theta d t *
           if h = 0 then 0 else stepMass a theta k (d + 2) (t - 1) (h - 1))

/-- Integrated product of the actual exponential waiting densities. -/
noncomputable def clockIntegral : List ℝ → ℝ≥0∞
  | [] => 1
  | q :: qs => ∫⁻ x : ℝ, exponentialPDF q x * clockIntegral qs

/-- Conditional jump probability times the normalized waiting density. -/
noncomputable def eventDensity (q c x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c / q) * exponentialPDF q x

def orientPair {A : Type*} (p : A × A) (b : Bool) : A × A :=
  if b then (p.2, p.1) else p

/-- Every asymmetric donor-parent pair has one independently observable orientation bit. -/
abbrev OrientationIndex {I : Type*} (p : I → ℕ × ℕ) := {i : I // (p i).1 ≠ (p i).2}

noncomputable def markingVector {I : Type*} (p : I → ℕ × ℕ)
    (b : OrientationIndex p → Bool) (i : I) : ℕ × ℕ :=
  if hi : (p i).1 ≠ (p i).2 then orientPair (p i) (b ⟨i, hi⟩) else p i

/-- Reassign desired hybrid-count mass while retaining the conditional network law. -/
noncomputable def retarget {A B : Type*} (w : A → ℝ) (key : A → B) (old target : B → ℝ) (x : A) : ℝ :=
  w x * target (key x) / old (key x)

noncomputable def fibreMass {A B : Type*} [Fintype A] [DecidableEq B]
    (w : A → ℝ) (key : A → B) (b : B) : ℝ := ∑ a, if key a = b then w a else 0

end AlloppPrior
