module

public import Mathlib

@[expose] public section

open scoped BigOperators

-- BEGIN SHARED DEFINITIONS
namespace AnnotatedWSP

inductive Step where
  | profile | query | diagonal
  deriving DecidableEq

inductive Mode where
  | query | diagonal
  deriving DecidableEq

inductive PairEvent where
  | profile | query | match
  deriving DecidableEq

/-- Costs are fixed in coordinates of consumed residues. -/
structure PairTerms where
  matched : ℕ → ℕ → ℚ
  openProfile : ℕ → ℕ → ℚ
  extendProfile : ℕ → ℕ → ℚ
  openQuery : ℕ → ℕ → ℚ
  extendQuery : ℕ → ℕ → ℚ
  weight : ℚ

structure Row where
  /-- Column indices start at one. The computation never consults column zero. -/
  occupied : ℕ → Bool
  terms : PairTerms

def Row.residueCount (row : Row) (i : ℕ) : ℕ :=
  ((List.range i).filter fun k => row.occupied (k + 1)).length

def Row.lastOccupied (row : Row) (i : ℕ) : ℕ :=
  (List.range i).foldl (fun pos k => if row.occupied (k + 1) then k + 1 else pos) 0

def priorQueryEvent (row : Row) (k : ℕ) : Mode → Option PairEvent
  | .query => some .query
  | .diagonal =>
      if k = 0 then none else if row.occupied k then some .match else some .query

def afterProfileRun (row : Row) (k i : ℕ) (mode : Mode) : Option PairEvent :=
  (List.range (i - k)).foldl
    (fun last next => if row.occupied (k + next + 1) then some .profile else last)
    (priorQueryEvent row k mode)

def Step.profileAdvance : Step → ℕ
  | .query => 0
  | _ => 1

def Step.queryAdvance : Step → ℕ
  | .profile => 0
  | _ => 1

def legalPath (width queryLength : ℕ) (path : List Step) : Prop :=
  (path.map Step.profileAdvance).sum = width ∧
    (path.map Step.queryAdvance).sum = queryLength

def rowEvent (row : Row) (i : ℕ) : Step → Option PairEvent
  | .profile => if row.occupied (i + 1) then some .profile else none
  | .query => some .query
  | .diagonal => if row.occupied (i + 1) then some .match else some .query

def columnScore (terms : PairTerms) (p q : ℕ) (previous : Option PairEvent) :
    Option PairEvent → ℚ
  | none => 0
  | some .match => terms.weight * terms.matched p q
  | some .profile => -terms.weight *
      (terms.extendProfile p q + if previous = some .profile then 0 else terms.openProfile p q)
  | some .query => -terms.weight *
      (terms.extendQuery p q + if previous = some .query then 0 else terms.openQuery p q)

/-- Direct projected-pair scoring, with double gaps leaving the last event unchanged. -/
def rowScoreFrom (row : Row) : List Step → ℕ → ℕ → Option PairEvent → ℚ
  | [], _, _, _ => 0
  | step :: rest, i, j, previous =>
      let nextI := i + step.profileAdvance
      let nextJ := j + step.queryAdvance
      let event := rowEvent row i step
      let last := event.orElse (fun _ => previous)
      columnScore row.terms (row.residueCount nextI) nextJ previous event +
        rowScoreFrom row rest nextI nextJ last

def crossScore {r : ℕ} (rows : Fin r → Row) (path : List Step) : ℚ :=
  ∑ t, rowScoreFrom (rows t) path 0 0 none

def profileIncrement (row : Row) (k i j : ℕ) : ℚ :=
  if row.occupied (i + 1) then
    let p := row.residueCount (i + 1)
    -row.terms.weight * (row.terms.extendProfile p j +
      if row.lastOccupied i ≤ k then row.terms.openProfile p j else 0)
  else 0

def queryIncrement (row : Row) (k i j : ℕ) (lastMode nextMode : Mode) : ℚ :=
  if nextMode = .diagonal ∧ row.occupied (i + 1) = true then
    let p := row.residueCount (i + 1)
    row.terms.weight * row.terms.matched p (j + 1)
  else
    let p := row.residueCount i
    let h := row.lastOccupied i
    -row.terms.weight * (row.terms.extendQuery p (j + 1) +
      if k < h ∨ (k = h ∧ lastMode = .diagonal) then row.terms.openQuery p (j + 1) else 0)

def runCost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (i - k), ∑ t, profileIncrement (rows t) k (k + a) j

def nextCost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ) (prev next : Mode) : ℚ :=
  ∑ t, queryIncrement (rows t) k i j prev next

def maxScore (values : List ℚ) : Option ℚ :=
  match values with
  | [] => none
  | first :: rest => some (rest.foldl max first)

def modes : List Mode := [.query, .diagonal]

/-- Scalar recurrence used to specify the sweep. The implementation applies the updates in bulk. -/
def layer {r : ℕ} (rows : Fin r → Row) : ℕ → ℕ → Mode → Option ℚ
  | 0, i, mode => if i = 0 ∧ mode = .diagonal then some 0 else none
  | j + 1, i, mode =>
      if i = 0 ∧ mode = .diagonal then none else
        let boundary := if mode = .diagonal then i - 1 else i
        let candidates := (List.range (boundary + 1)).flatMap fun k =>
          modes.filterMap fun prev =>
            (layer rows j k prev).map fun value =>
              value + runCost rows k boundary j + nextCost rows k boundary j prev mode
        maxScore candidates

def optimum {r : ℕ} (rows : Fin r → Row) (width queryLength : ℕ) : Option ℚ :=
  maxScore ((List.range (width + 1)).flatMap fun k =>
    modes.filterMap fun mode =>
      (layer rows queryLength k mode).map fun value =>
        value + runCost rows k width queryLength)

abbrev Alignment (n : ℕ) (α : Type) := List (Fin n → Option α)

def preservesRows {n : ℕ} {α : Type} (words : Fin n → List α)
    (alignment : Alignment n α) : Prop :=
  (∀ i, (alignment.filterMap fun col => col i) = words i) ∧
    (∀ col ∈ alignment, ∃ i, (col i).isSome = true)

def projectedPair {n : ℕ} {α : Type} (alignment : Alignment n α) (i j : Fin n) :
    List (Option α × Option α) :=
  alignment.filterMap fun col =>
    if (col i).isSome || (col j).isSome then some (col i, col j) else none

def withoutRow {n : ℕ} {α : Type} (a : Alignment n α) (q : Fin n) : Alignment n α :=
  (a.map fun col i => if i = q then none else col i).filter
    (fun col => decide ((Finset.univ.filter fun i : Fin n => (col i).isSome = true).Nonempty))

def sameRetainedRows {n : ℕ} {α : Type} (a b : Alignment n α) (q : Fin n) : Prop :=
  withoutRow a q = withoutRow b q

abbrev PairScorer (n : ℕ) (α : Type) :=
  Fin n → Fin n → List (Option α × Option α) → ℚ

def wsp {n : ℕ} {α : Type} (score : PairScorer n α) (a : Alignment n α) : ℚ :=
  ∑ i, ∑ j, if i < j then score i j (projectedPair a i j) else 0

def crossWsp {n : ℕ} {α : Type} (score : PairScorer n α) (a : Alignment n α)
    (q : Fin n) : ℚ :=
  ∑ i, ∑ j, if i < j ∧ (i = q ∨ j = q) then score i j (projectedPair a i j) else 0

end AnnotatedWSP
-- END SHARED DEFINITIONS

namespace AnnotatedWSPChallenge

open AnnotatedWSP

theorem profile_opens_iff (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode ≠ some .profile ↔ row.lastOccupied i ≤ k := by
  sorry

theorem query_opens_iff (row : Row) (k i : ℕ) (mode : Mode) (hki : k ≤ i) :
    afterProfileRun row k i mode ≠ some .query ↔
      k < row.lastOccupied i ∨ (k = row.lastOccupied i ∧ mode = .diagonal) := by
  sorry

theorem profile_run_cost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ)
    (mode : Mode) (hki : k ≤ i) :
    runCost rows k i j =
      ∑ t, rowScoreFrom (rows t) (List.replicate (i - k) .profile) k j
        (priorQueryEvent (rows t) k mode) := by
  sorry

theorem final_query_step_cost {r : ℕ} (rows : Fin r → Row) (k i j : ℕ)
    (previous next : Mode) (hki : k ≤ i) :
    nextCost rows k i j previous next =
      ∑ t, rowScoreFrom (rows t) [if next = .diagonal then .diagonal else .query] i j
        (afterProfileRun (rows t) k i previous) := by
  sorry

theorem singleton_update_optimal {r : ℕ} (rows : Fin r → Row) (width queryLength : ℕ) :
    ∃ path : List Step, legalPath width queryLength path ∧
      optimum rows width queryLength = some (crossScore rows path) ∧
      ∀ alt, legalPath width queryLength alt → crossScore rows alt ≤ crossScore rows path := by
  sorry

theorem wsp_difference_eq_cross {n : ℕ} {α : Type} (score : PairScorer n α)
    (before after : Alignment n α) (q : Fin n) (hRetained : sameRetainedRows before after q) :
    wsp score after - wsp score before = crossWsp score after q - crossWsp score before q := by
  sorry

theorem fixed_alignments_finite {n : ℕ} {α : Type} (words : Fin n → List α) :
    {a : Alignment n α | preservesRows words a}.Finite := by
  sorry

theorem no_infinite_strict_refinement {n : ℕ} {α : Type} (words : Fin n → List α)
    (score : PairScorer n α) (steps : ℕ → Alignment n α)
    (hValid : ∀ t, preservesRows words (steps t)) :
    ¬ (∀ t, wsp score (steps t) < wsp score (steps (t + 1))) := by
  sorry

theorem stable_sweep_local_optimum {n : ℕ} {α : Type} (words : Fin n → List α)
    (score : PairScorer n α) (a : Alignment n α) (hValid : preservesRows words a)
    (hSweep : ∀ q : Fin n, ∃ best : Alignment n α, preservesRows words best ∧
      sameRetainedRows a best q ∧ crossWsp score best q ≤ crossWsp score a q ∧
      ∀ alt, preservesRows words alt → sameRetainedRows a alt q →
        crossWsp score alt q ≤ crossWsp score best q) :
    ∀ q : Fin n, ∀ alt, preservesRows words alt → sameRetainedRows a alt q →
      wsp score alt ≤ wsp score a := by
  sorry

end AnnotatedWSPChallenge
