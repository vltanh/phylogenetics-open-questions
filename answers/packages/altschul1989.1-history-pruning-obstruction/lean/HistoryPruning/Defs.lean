import Mathlib

/-!
The scoring semantics are natural affine gaps: double-gap columns are removed
before scoring each row pair; a run of `l` one-sided moves costs `g + e*l`.
The two letters of row i are a private letter x_i and the common letter z.
All unequal letters have substitution cost s. No theorem is assumed here.
-/

-- BEGIN SHARED DEFINITIONS
open scoped BigOperators

namespace HistoryPruning

inductive Order3 where
  | before | tied | after
  deriving DecidableEq, Fintype, Repr

inductive Move where
  | left | right | both
  deriving DecidableEq, Fintype, Repr

def flip : Order3 → Order3
  | .before => .after
  | .tied => .tied
  | .after => .before

def cmp (a b : ℕ) : Order3 :=
  if a < b then .before else if a = b then .tied else .after

def stage : Order3 → List Move
  | .before => [.left, .right]
  | .tied => [.both]
  | .after => [.right, .left]

def leftCount : List Move → ℕ
  | [] => 0
  | .left :: p => leftCount p + 1
  | .right :: p => leftCount p
  | .both :: p => leftCount p + 1

def rightCount : List Move → ℕ
  | [] => 0
  | .left :: p => rightCount p
  | .right :: p => rightCount p + 1
  | .both :: p => rightCount p + 1

/-- All pairwise alignment paths consuming m and n letters, respectively. -/
def paths : ℕ → ℕ → List (List Move)
  | 0, 0 => [[]]
  | m + 1, 0 => (paths m 0).map (Move.left :: ·)
  | 0, n + 1 => (paths 0 n).map (Move.right :: ·)
  | m + 1, n + 1 =>
      (paths m (n + 1)).map (Move.left :: ·) ++
      (paths (m + 1) n).map (Move.right :: ·) ++
      (paths m n).map (Move.both :: ·)
termination_by m n => m + n

/-- Score a path, remembering the previous non-double-gap move.
Only the pair of second letters is an equal-letter substitution. -/
def score (g e s : ℚ) (i j : ℕ) (previous : Option Move) : List Move → ℚ
  | [] => 0
  | .left :: p =>
      e + (if previous = some .left then 0 else g) +
        score g e s (i + 1) j (some .left) p
  | .right :: p =>
      e + (if previous = some .right then 0 else g) +
        score g e s i (j + 1) (some .right) p
  | .both :: p =>
      (if i = 1 ∧ j = 1 then 0 else s) +
        score g e s (i + 1) (j + 1) (some .both) p

def pairPrefix (g e s : ℚ) (p : Order3) : ℚ :=
  score g e s 0 0 none (stage p)

def pairFull (g e s : ℚ) (p r : Order3) : ℚ :=
  score g e s 0 0 none (stage p ++ stage r)

def indicator (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

def merges (p q : Order3) : ℚ := indicator (p ≠ .tied ∧ q = .tied)
def splits (p q : Order3) : ℚ := indicator (p = .tied ∧ q ≠ .tied)
def reversals (p q : Order3) : ℚ :=
  indicator ((p = .before ∧ q = .after) ∨ (p = .after ∧ q = .before))

abbrev Rank (n : ℕ) := Fin n → Fin n
abbrev Matrix (n : ℕ) := Fin n → Fin n → Order3

def rankMatrix {n : ℕ} (p : Rank n) : Matrix n :=
  fun i j => cmp (p i).val (p j).val

/-- Two rank vectors name the same history exactly when all pair comparisons agree.
This finite set contains one object per ordered partition, with no artificial
duplication caused by unused column numbers. -/
def historySet (n : ℕ) : Finset (Matrix n) :=
  Finset.univ.image rankMatrix

abbrev History (n : ℕ) := {p : Matrix n // p ∈ historySet n}

def asHistory {n : ℕ} (p : Rank n) : History n :=
  ⟨rankMatrix p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩⟩

def rowPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

def pairCount (n : ℕ) : ℚ := (rowPairs n).card

def prefixCost {n : ℕ} (g e s : ℚ) (p : History n) : ℚ :=
  ∑ ij ∈ rowPairs n, pairPrefix g e s (p.val ij.1 ij.2)

def completionCost {n : ℕ} (g e s : ℚ) (p r : Matrix n) : ℚ :=
  ∑ ij ∈ rowPairs n, pairFull g e s (p ij.1 ij.2) (r ij.1 ij.2)

def reverseMatrix {n : ℕ} (p : Matrix n) : Matrix n :=
  fun i j => flip (p i j)

def tiedMatrix (n : ℕ) : Matrix n := fun _ _ => .tied

def tieCount {n : ℕ} (p : History n) : ℚ :=
  ∑ ij ∈ rowPairs n, indicator (p.val ij.1 ij.2 = .tied)

def mergeCount {n : ℕ} (p q : History n) : ℚ :=
  ∑ ij ∈ rowPairs n, merges (p.val ij.1 ij.2) (q.val ij.1 ij.2)

def splitCount {n : ℕ} (p q : History n) : ℚ :=
  ∑ ij ∈ rowPairs n, splits (p.val ij.1 ij.2) (q.val ij.1 ij.2)

def reversalCount {n : ℕ} (p q : History n) : ℚ :=
  ∑ ij ∈ rowPairs n, reversals (p.val ij.1 ij.2) (q.val ij.1 ij.2)

/-- Continuationwise dominance, permitting every realizable suffix order. -/
def Dominates {n : ℕ} (g e s : ℚ) (q p : History n) : Prop :=
  ∀ r : History n, completionCost g e s q.val r.val ≤
    completionCost g e s p.val r.val

/-- Exact cost-to-go bound pruning can discard p only if every completion is
at least the incumbent. This predicate uses the stronger, >= threshold. -/
def BoundPrunable {n : ℕ} (g e s U : ℚ) (p : History n) : Prop :=
  ∀ r : History n, U ≤ completionCost g e s p.val r.val

/-- Relaxing consistency between different row pairs only enlarges the feasible
set. Each actual alignment induces paths with these two consumption counts. -/
def PairFamily (n : ℕ) := Fin n × Fin n → List Move

def ValidPairFamily {n : ℕ} (f : PairFamily n) : Prop :=
  ∀ ij ∈ rowPairs n, leftCount (f ij) = 2 ∧ rightCount (f ij) = 2

def familyScore {n : ℕ} (g e s : ℚ) (f : PairFamily n) : ℚ :=
  ∑ ij ∈ rowPairs n, score g e s 0 0 none (f ij)

def stagedFamily {n : ℕ} (p r : Matrix n) : PairFamily n :=
  fun ij => stage (p ij.1 ij.2) ++ stage (r ij.1 ij.2)

/-- An actual multiple alignment is a list of residue-emitting column sets.
Empty columns are harmless and may be removed; every row emits two letters. -/
def ValidAlignment {n : ℕ} (a : List (Finset (Fin n))) : Prop :=
  ∀ i, (a.filter (fun c => i ∈ c)).length = 2

def project {n : ℕ} (i j : Fin n) : List (Finset (Fin n)) → List Move
  | [] => []
  | c :: a =>
      if i ∈ c then
        if j ∈ c then .both :: project i j a else .left :: project i j a
      else
        if j ∈ c then .right :: project i j a else project i j a

def alignmentScore {n : ℕ} (g e s : ℚ) (a : List (Finset (Fin n))) : ℚ :=
  familyScore g e s (fun ij => project ij.1 ij.2 a)


/-- Merge sorted emission-time lists; double gaps do not occur in the output. -/
def mergeTimes : List ℕ → List ℕ → List Move
  | [], b => List.replicate b.length .right
  | a, [] => List.replicate a.length .left
  | a :: aa, b :: bb =>
      if a < b then .left :: mergeTimes aa (b :: bb)
      else if a = b then .both :: mergeTimes aa bb
      else .right :: mergeTimes (a :: aa) bb
termination_by a b => a.length + b.length

/-- This is an actual multiple alignment: each row's two emission times are
strictly increasing. Sorting all occupied times gives its usual column matrix. -/

structure Placement (n : ℕ) where
  first : Fin n → ℕ
  second : Fin n → ℕ
  increasing : ∀ i, first i < second i

def stagedPlacement {n : ℕ} (p r : Rank n) : Placement n where
  first i := (p i).val
  second i := n + (r i).val
  increasing i := lt_of_lt_of_le (p i).isLt (Nat.le_add_right n (r i).val)

def placementProjection {n : ℕ} (a : Placement n) (i j : Fin n) : List Move :=
  mergeTimes [a.first i, a.second i] [a.first j, a.second j]

def placementScore {n : ℕ} (g e s : ℚ) (a : Placement n) : ℚ :=
  familyScore g e s (fun ij => placementProjection a ij.1 ij.2)

def reverseRank {n : ℕ} (p : Rank n) : Rank n := fun i => (p i).rev

def synchronous (n : ℕ) : List (Finset (Fin n)) := [Finset.univ, Finset.univ]

def synchronousPlacement (n : ℕ) : Placement n where
  first _ := 0
  second _ := 1
  increasing _ := by decide

def incumbentRank (n : ℕ) : Rank (n + 2) :=
  fun i => if i = Fin.last (n + 1) then 0 else 1

def incumbentPlacement (n : ℕ) : Placement (n + 2) :=
  stagedPlacement (fun i => i) (incumbentRank n)

def incumbentValue (n : ℕ) (g e : ℚ) : ℚ :=
  2 * (g + e) * pairCount (n + 2) + (g + 2 * e) * (n + 1)

def nearDelta (n : ℕ) : ℚ := 1 / (n + 2)

def nearOptimum (n : ℕ) : ℚ := (4 - nearDelta n) * pairCount (n + 2)

end HistoryPruning
-- END SHARED DEFINITIONS
