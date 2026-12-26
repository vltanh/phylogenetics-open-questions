import Mathlib

/-! Independent statement file: no import of the proof development.
The only admission placeholders in the package are the deliberate targets below. -/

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

namespace HistoryPruningChallenge

open HistoryPruning

theorem staged_projection {n : ℕ} (p r : Rank n) (i j : Fin n) :
    placementProjection (stagedPlacement p r) i j =
      stage (rankMatrix p i j) ++ stage (rankMatrix r i j) := by
  sorry

theorem completed_history_realization {n : ℕ} (p r : History n) :
    ∃ a : Placement n, ∀ g e s : ℚ,
      placementScore g e s a = completionCost g e s p.val r.val := by
  sorry

theorem prefix_formula {n : ℕ} (g e δ : ℚ) (p : History n) :
    prefixCost g e (2 * (g + e) - δ) p =
      2 * (g + e) * pairCount n - δ * tieCount p := by
  sorry

theorem sync_completion {n : ℕ} (g e s : ℚ) (p : History n) :
    completionCost g e s p.val (tiedMatrix n) = prefixCost g e s p := by
  sorry

theorem exposure_identity {n : ℕ} (g e δ : ℚ) (p q : History n) :
    completionCost g e (2 * (g + e) - δ) q.val (reverseMatrix p.val) -
      completionCost g e (2 * (g + e) - δ) p.val (reverseMatrix p.val) =
      (g - δ) * mergeCount p q + δ * splitCount p q + g * reversalCount p q := by
  sorry

theorem every_history_exposed {n : ℕ} (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (p q : History n) (hne : p ≠ q) :
    completionCost g e (2 * (g + e) - δ) p.val (reverseMatrix p.val) <
      completionCost g e (2 * (g + e) - δ) q.val (reverseMatrix p.val) := by
  sorry

theorem no_dominance {n : ℕ} (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (p q : History n) (hne : p ≠ q) :
    ¬ Dominates g e (2 * (g + e) - δ) q p := by
  sorry

theorem history_count_bounds (n : ℕ) :
    n.factorial ≤ Fintype.card (History n) ∧
      Fintype.card (History n) ≤ n ^ n := by
  sorry

theorem exact_optimum (n : ℕ) (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e)) :
    IsLeast {v : ℚ | ∃ a : List (Finset (Fin n)),
      ValidAlignment a ∧ alignmentScore g e s a = v} (s * pairCount n) := by
  sorry

theorem exact_placement_optimum (n : ℕ) (g e s : ℚ) (hg : 0 ≤ g) (he : 0 ≤ e)
    (hs : 0 ≤ s) (hsmax : s ≤ 2 * (g + e)) :
    IsLeast {v : ℚ | ∃ a : Placement n, placementScore g e s a = v}
      (s * pairCount n) := by
  sorry

theorem twice_pairCount (n : ℕ) :
    2 * pairCount n = (n : ℚ) * ((n : ℚ) - 1) := by
  sorry

theorem incumbent_score (n : ℕ) (g e s : ℚ) :
    placementScore g e s (incumbentPlacement n) = incumbentValue n g e := by
  sorry

theorem all_survive_feasible_incumbent (n : ℕ) (g e δ : ℚ)
    (hδ : 0 < δ) (hg : δ < g) (he : 0 ≤ e) :
    (∃ a : Placement (n + 2),
      placementScore g e (2 * (g + e) - δ) a = incumbentValue n g e) ∧
    (∀ p : History (n + 2),
      ¬ BoundPrunable g e (2 * (g + e) - δ) (incumbentValue n g e) p) ∧
    (∀ p q : History (n + 2), p ≠ q →
      ¬ Dominates g e (2 * (g + e) - δ) q p) := by
  sorry

theorem near_parameters (n : ℕ) : 0 < nearDelta n ∧ nearDelta n < 1 := by
  sorry

theorem near_optimum (n : ℕ) :
    IsLeast {v : ℚ | ∃ a : Placement (n + 2),
      placementScore 1 1 (4 - nearDelta n) a = v} (nearOptimum n) := by
  sorry

theorem near_ratio (n : ℕ) :
    incumbentValue n 1 1 / nearOptimum n = 1 + 7 / (4 * (n + 2 : ℚ) - 1) := by
  sorry

end HistoryPruningChallenge
