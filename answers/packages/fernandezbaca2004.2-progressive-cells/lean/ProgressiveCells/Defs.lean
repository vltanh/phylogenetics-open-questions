module

public import Mathlib

open scoped BigOperators

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace ProgressiveCells

abbrev Parameter (d : ℕ) := Fin d → ℝ
abbrev RationalParameter (d : ℕ) := Fin d → ℚ

noncomputable def realPoint {d : ℕ} (x : RationalParameter d) : Parameter d :=
  fun j => x j

structure Score (d : ℕ) where
  constant : ℚ
  linear : Fin d → ℚ

variable {d : ℕ}

noncomputable def Score.evaluate (s : Score d) (x : Parameter d) : ℝ :=
  (s.constant : ℝ) + ∑ j, (s.linear j : ℝ) * x j

def Score.difference (s t : Score d) : Score d :=
  ⟨s.constant - t.constant, fun j => s.linear j - t.linear j⟩

structure Constraint (d : ℕ) where
  score : Score d
  strict : Bool

def Constraint.Holds (r : Constraint d) (x : Parameter d) : Prop :=
  if r.strict then 0 < r.score.evaluate x else 0 ≤ r.score.evaluate x

def inside (region : List (Constraint d)) (x : Parameter d) : Prop :=
  ∀ r ∈ region, r.Holds x

/-- A smaller numeric identifier gives an earlier tie priority. -/
structure Candidate (d : ℕ) where
  id : ℕ
  score : Score d

def Wins (choices : List (Candidate d)) (chosen : ℕ) (x : Parameter d) : Prop :=
  ∃ p ∈ choices, p.id = chosen ∧ ∀ q ∈ choices,
    (if q.id < chosen then q.score.evaluate x < p.score.evaluate x
     else q.score.evaluate x ≤ p.score.evaluate x)

def winConstraints (choices : List (Candidate d)) (chosen : ℕ) : List (Constraint d) :=
  match choices.find? (fun p => p.id == chosen) with
  | none => []
  | some p => choices.map (fun q => ⟨p.score.difference q.score, decide (q.id < chosen)⟩)

structure StageSystem (d : ℕ) where
  steps : ℕ
  choices : List ℕ → List (Candidate d)

def StageSystem.Valid (S : StageSystem d) : Prop :=
  ∀ «prefix», «prefix».length < S.steps →
    S.choices «prefix» ≠ [] ∧ ((S.choices «prefix»).map Candidate.id).Nodup

def StageSystem.Feasible (S : StageSystem d) (trace : List ℕ) : Prop :=
  trace.length = S.steps ∧
  ∀ i, i < S.steps → ∃ id ∈ (S.choices (trace.take i)).map Candidate.id, «trace»[i]? = some id

def StageSystem.Runs (S : StageSystem d) (trace : List ℕ) (x : Parameter d) : Prop :=
  trace.length = S.steps ∧
  ∀ i, i < S.steps → ∃ id, «trace»[i]? = some id ∧ Wins (S.choices (trace.take i)) id x

def StageSystem.constraints (S : StageSystem d) (trace : List ℕ) : List (Constraint d) :=
  (List.range S.steps).flatMap (fun i =>
    winConstraints (S.choices (trace.take i)) («trace»[i]?.getD 0))

def BoundedRegion (region : List (Constraint d)) : Prop :=
  ∃ B : ℝ, ∀ x, inside region x → ∀ i, |x i| ≤ B

/-- Oracles answer the same deterministic comparison at rational points. -/
def OracleCorrect (S : StageSystem d) (pick : List ℕ → RationalParameter d → ℕ) : Prop :=
  ∀ «prefix» x, «prefix».length < S.steps → Wins (S.choices «prefix») (pick «prefix» x) (realPoint x)

/-- All syntactically legal trace extensions, before checking parameters. -/
def StageSystem.possible (S : StageSystem d) : ℕ → List ℕ → List (List ℕ)
  | 0, «prefix» => [«prefix»]
  | remaining + 1, «prefix» =>
    (S.choices «prefix»).flatMap (fun p => S.possible remaining («prefix» ++ [p.id]))

noncomputable def realizedTraceCount (S : StageSystem d) (domain : List (Constraint d)) : ℕ := by
  classical
  exact ((S.possible S.steps []).toFinset.filter (fun t =>
    ∃ x, inside domain x ∧ S.Runs t x)).card

/-- A relative interior point permits a short extension of every segment ending there. -/
def RelativePoint (face : Set (Parameter d)) (x : Parameter d) : Prop :=
  x ∈ face ∧ ∀ y ∈ face, ∃ z ∈ face, ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    x = (fun j => (1 - t) * y j + t * z j)

structure Probe (d : ℕ) where
  «prefix» : List ℕ
  point : RationalParameter d

def ReportsTrace {d : ℕ} (pick : List ℕ → RationalParameter d → ℕ)
    (queries : List (Probe d)) (trace : List ℕ) : Prop :=
  ∀ i, i < trace.length → ∃ query ∈ queries,
    query.«prefix» = trace.take i ∧ «trace»[i]? = some (pick query.«prefix» query.point)

inductive GuideTree (Alphabet : Type)
  | input (row : ℕ) (word : List Alphabet)
  | branch (left right : GuideTree Alphabet)

def GuideTree.rows {Alphabet : Type} : GuideTree Alphabet → Finset ℕ
  | .input row _ => {row}
  | .branch left right => left.rows ∪ right.rows

def GuideTree.WellLabeled {Alphabet : Type} : GuideTree Alphabet → Prop
  | .input _ _ => True
  | .branch left right => Disjoint left.rows right.rows ∧ left.WellLabeled ∧ right.WellLabeled

abbrev Column (Alphabet : Type) := ℕ → Option Alphabet
abbrev Profile (Alphabet : Type) := List (Column Alphabet)

def combineColumns {Alphabet : Type} (left right : Column Alphabet) : Column Alphabet :=
  fun j => match left j with
  | none => right j
  | some a => some a

inductive Move
  | left
  | right
  | both

inductive Merge {Alphabet : Type} :
    Profile Alphabet → Profile Alphabet → List Move → Profile Alphabet → Prop
  | zero : Merge [] [] [] []
  | takeLeft {L R O : Profile Alphabet} {m : List Move} {l : Column Alphabet} :
      Merge L R m O → Merge (l :: L) R (.left :: m) (l :: O)
  | takeRight {L R O : Profile Alphabet} {m : List Move} {r : Column Alphabet} :
      Merge L R m O → Merge L (r :: R) (.right :: m) (r :: O)
  | takeBoth {L R O : Profile Alphabet} {m : List Move} {l r : Column Alphabet} :
      Merge L R m O → Merge (l :: L) (r :: R) (.both :: m) (combineColumns l r :: O)

inductive MergeTrace
  | input
  | branch (left right : MergeTrace) (moves : List Move)

inductive Realizes {Alphabet : Type} : GuideTree Alphabet → MergeTrace → Profile Alphabet → Prop
  | input (row : ℕ) (word : List Alphabet) :
      Realizes (.input row word) .input (word.map (fun a j => if row = j then some a else none))
  | branch {L R : GuideTree Alphabet} {tl tr : MergeTrace} {l r out : Profile Alphabet}
      {moves : List Move} :
      Realizes L tl l → Realizes R tr r → Merge l r moves out →
      Realizes (.branch L R) (.branch tl tr moves) out

end ProgressiveCells
-- END SHARED DEFINITIONS
