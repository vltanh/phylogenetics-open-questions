import Mathlib

/-! Independent Challenge. All target holes are intentional.
This file does not import the proof library or Solution. -/

-- BEGIN SHARED DEFINITIONS
noncomputable section

namespace CertifiedSelection

open scoped BigOperators

def pathWeight {E : Type*} (f : E → ℝ) : List E → ℝ
  | [] => 1
  | e :: p => f e * pathWeight f p

def pathMass {E : Type*} (paths : Finset (List E)) (f : E → ℝ) : ℝ :=
  ∑ p ∈ paths, pathWeight f p

inductive IndexTree where
  | leaf : ℕ → IndexTree
  | fork : IndexTree → IndexTree → IndexTree
  deriving DecidableEq, Repr

def members : IndexTree → List ℕ
  | .leaf h => [h]
  | .fork a b => members a ++ members b

def minimumId : IndexTree → ℕ
  | .leaf h => h
  | .fork a b => min (minimumId a) (minimumId b)

def coefficientEnvelope {E : Type*} (f : ℕ → E → ℝ) : IndexTree → E → ℝ
  | .leaf h => f h
  | .fork a b => fun e => max (coefficientEnvelope f a e) (coefficientEnvelope f b e)

/-- Larger scores rank first, followed by smaller model identifiers. -/
def RankedBefore (s : ℕ → ℝ) (i j : ℕ) : Prop :=
  s j < s i ∨ (s j = s i ∧ i ≤ j)

/-- An exact candidate ranks before an optimistic frontier bound. -/
def BeforeBound (score upper : ℝ) (candidate least : ℕ) : Prop :=
  upper < score ∨ (upper = score ∧ candidate ≤ least)

def TopK (candidates selected : Finset ℕ) (s : ℕ → ℝ) (k : ℕ) : Prop :=
  selected ⊆ candidates ∧ selected.card = k ∧
    ∀ i ∈ selected, ∀ j ∈ candidates, j ∉ selected → RankedBefore s i j

/-- Exact WITCH support algebra after fixing the selected HMMs.
The count is zero for unsupported pairs and is the nongap count otherwise. -/
def edgeWeight {E : Type*} (selected : Finset ℕ) (mass : ℕ → ℝ)
    (count : ℕ → E → ℝ) (e : E) : ℝ :=
  ∑ h ∈ selected, mass h * count h e

def consensusObjective {E : Type*} (selected : Finset ℕ) (mass : ℕ → ℝ)
    (count : ℕ → E → ℝ) (pairs : Finset E) : ℝ :=
  ∑ e ∈ pairs, edgeWeight selected mass count e

def normalizedObjective {E : Type*} (selected : Finset ℕ) (mass : ℕ → ℝ)
    (count : ℕ → E → ℝ) (Z : ℝ) (pairs : Finset E) : ℝ :=
  ∑ e ∈ pairs, edgeWeight selected mass count e / Z

structure Counts where
  rows : ℕ
  oddA : ℕ
  evenC : ℕ
  deriving DecidableEq, Repr

/-- `true` is A and `false` is C in the displayed two-site training motifs. -/
def motifCounts (data : List (Bool × Bool)) : Counts :=
  ⟨data.length, (data.filter fun r => r.1).length,
    (data.filter fun r => !r.2).length⟩

def rowsA1 : List (Bool × Bool) :=
  List.replicate 5 (true, true) ++ List.replicate 10 (true, false) ++
    List.replicate 5 (false, false)

def rowsA2 : List (Bool × Bool) :=
  List.replicate 9 (true, true) ++ List.replicate 10 (false, true) ++
    [(false, false)]

def rowsB : List (Bool × Bool) :=
  List.replicate 9 (true, true) ++ List.replicate 11 (false, false)

def rowsA : List (Bool × Bool) := rowsA1 ++ rowsA2
def rowsRight : List (Bool × Bool) := rowsB ++ rowsB
def rowsRoot : List (Bool × Bool) := rowsA ++ rowsRight

/-- Add-one smoothing on the full four-letter DNA alphabet. -/
def pairProbability (c : Counts) : ℝ :=
  (((c.oddA : ℝ) + 1) / ((c.rows : ℝ) + 4)) *
    (((c.evenC : ℝ) + 1) / ((c.rows : ℝ) + 4))

def trainedScore (c : Counts) (t : ℕ) : ℝ := (c.rows : ℝ) * pairProbability c ^ t

def rootScore (t : ℕ) : ℝ := 80 * (559 / 2352 : ℝ) ^ t
def leftScore (t : ℕ) : ℝ := 40 * (425 / 1936 : ℝ) ^ t
def rightScore (t : ℕ) : ℝ := 40 * (437 / 1936 : ℝ) ^ t
def hiddenScore (t : ℕ) : ℝ := 20 * (4 / 9 : ℝ) ^ t
def otherLeftScore (t : ℕ) : ℝ := 20 * (5 / 144 : ℝ) ^ t
def rightLeafScore (t : ℕ) : ℝ := 20 * (5 / 24 : ℝ) ^ t

/-- Best score seen along the stated greedy child-selection rule.
At a child tie the left child is visited. Both immediate children are scored. -/
def hierarchicalScore (t : ℕ) : ℝ :=
  max (rootScore t) (max (leftScore t) (max (rightScore t)
    (if leftScore t < rightScore t then rightLeafScore t
      else max (hiddenScore t) (otherLeftScore t))))

def earlyStopScore (t : ℕ) : ℝ :=
  if max (leftScore t) (rightScore t) < rootScore t then rootScore t
    else hierarchicalScore t

def replicatedLeftBase (k : ℕ) : ℝ :=
  ((24 * (k : ℝ) + 1) * (16 * (k : ℝ) + 1)) / (40 * (k : ℝ) + 4) ^ 2

def replicatedRightBase (k : ℕ) : ℝ :=
  ((18 * (k : ℝ) + 1) * (22 * (k : ℝ) + 1)) / (40 * (k : ℝ) + 4) ^ 2

def addCounts (a b : Counts) : Counts :=
  ⟨a.rows + b.rows, a.oddA + b.oddA, a.evenC + b.evenC⟩

def scaleCounts (k : ℕ) (c : Counts) : Counts :=
  ⟨k * c.rows, k * c.oddA, k * c.evenC⟩

inductive CopyShape where
  | leaf : CopyShape
  | fork : CopyShape → CopyShape → CopyShape
  deriving DecidableEq, Repr

def copies : CopyShape → ℕ
  | .leaf => 1
  | .fork a b => copies a + copies b

inductive TrainingTree where
  | leaf : Counts → TrainingTree
  | fork : TrainingTree → TrainingTree → TrainingTree
  deriving DecidableEq, Repr

def aggregate : TrainingTree → Counts
  | .leaf c => c
  | .fork a b => addCounts (aggregate a) (aggregate b)

def allNodeCounts : TrainingTree → List Counts
  | .leaf c => [c]
  | .fork a b => aggregate (.fork a b) :: (allNodeCounts a ++ allNodeCounts b)

/-- Leaf occurrences are separate fitted models, even when their counts agree. -/
def leafModels : TrainingTree → List Counts
  | .leaf c => [c]
  | .fork a b => leafModels a ++ leafModels b

def copiedBlock (c : Counts) : CopyShape → TrainingTree
  | .leaf => .leaf c
  | .fork a b => .fork (copiedBlock c a) (copiedBlock c b)

def replicatedLeft (shape : CopyShape) : TrainingTree :=
  .fork (copiedBlock ⟨20, 15, 15⟩ shape) (copiedBlock ⟨20, 9, 1⟩ shape)

def replicatedRight (shape : CopyShape) : TrainingTree :=
  .fork (copiedBlock ⟨20, 9, 11⟩ shape) (copiedBlock ⟨20, 9, 11⟩ shape)

def replicatedFamily (shape : CopyShape) : TrainingTree :=
  .fork (replicatedLeft shape) (replicatedRight shape)

def balancedCounts (c : Counts) : Prop := c.oddA + c.evenC = c.rows

/-- Both children are evaluated; descent follows the larger score.
The left branch breaks ties. Repeated occurrences in this trace cause no problem. -/
def greedyVisited (t : ℕ) : TrainingTree → List Counts
  | .leaf c => [c]
  | .fork a b =>
      [aggregate (.fork a b), aggregate a, aggregate b] ++
        (if trainedScore (aggregate a) t < trainedScore (aggregate b) t
          then greedyVisited t b else greedyVisited t a)

/-- The EarlyStop rule carries the best score encountered so far. -/
def earlyVisited (t : ℕ) (incumbent : ℝ) : TrainingTree → List Counts
  | .leaf c => [c]
  | .fork a b =>
      let root := trainedScore (aggregate (.fork a b)) t
      let left := trainedScore (aggregate a) t
      let right := trainedScore (aggregate b) t
      let best := max incumbent (max root (max left right))
      [aggregate (.fork a b), aggregate a, aggregate b] ++
        (if max left right < best then []
          else if left < right then earlyVisited t best b else earlyVisited t best a)

def Covered (j : ℕ) (queue : List IndexTree) : Prop :=
  ∃ a ∈ queue, j ∈ members a

def remainingForks (queue : List IndexTree) : ℕ :=
  (queue.map fun a => (members a).length - 1).sum

/-- A frontier can be reordered freely. Internal nodes can be refined in any order.
An exact model may leave the queue only ahead of all remaining optimistic keys. -/
inductive Search {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree) :
    List IndexTree → Finset ℕ → ℕ → ℕ → Prop where
  | start : Search paths f root [root] ∅ 0 0
  | permute {q r S n b} : Search paths f root q S n b → q.Perm r → Search paths f root r S n b
  | expand {a c q S n b} : Search paths f root (.fork a c :: q) S n b →
      Search paths f root (a :: c :: q) S n (b + 1)
  | emit {i q S n b} : Search paths f root (.leaf i :: q) S n b → i ∉ S →
      (∀ a ∈ q, BeforeBound (pathMass paths (f i))
        (pathMass paths (coefficientEnvelope f a)) i (minimumId a)) →
      Search paths f root q (insert i S) (n + 1) b

end CertifiedSelection
end
-- END SHARED DEFINITIONS

namespace CertifiedSelectionChallenge

open CertifiedSelection
open scoped BigOperators

theorem path_mass_monotone :
    ∀ {E : Type*} (paths : Finset (List E)) (f g : E → ℝ),
      (∀ e, 0 ≤ f e) → (∀ e, f e ≤ g e) → pathMass paths f ≤ pathMass paths g := by
  sorry

theorem envelope_sound :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ)
      (tree : IndexTree) (h : ℕ),
      (∀ i e, 0 ≤ f i e) → h ∈ members tree →
      pathMass paths (f h) ≤ pathMass paths (coefficientEnvelope f tree) := by
  sorry

theorem optimistic_rank_sound :
    ∀ (s : ℕ → ℝ) (i j least : ℕ) (upper : ℝ),
      s j ≤ upper → least ≤ j → BeforeBound (s i) upper i least → RankedBefore s i j := by
  sorry

theorem minimum_id_lower :
    ∀ (tree : IndexTree) (h : ℕ), h ∈ members tree → minimumId tree ≤ h := by
  sorry

theorem top_k_certificate :
    ∀ (candidates selected : Finset ℕ) (s : ℕ → ℝ) (k : ℕ)
      (upper : ℕ → ℝ) (least : ℕ → ℕ),
      selected ⊆ candidates → selected.card = k →
      (∀ j ∈ candidates, j ∉ selected → s j ≤ upper j ∧ least j ≤ j) →
      (∀ i ∈ selected, ∀ j ∈ candidates, j ∉ selected →
        BeforeBound (s i) (upper j) i (least j)) → TopK candidates selected s k := by
  sorry

theorem normalization_cancels :
    ∀ {E : Type*} (selected : Finset ℕ) (mass : ℕ → ℝ)
      (count : ℕ → E → ℝ) (Z : ℝ) (A B : Finset E),
      0 < Z →
      (normalizedObjective selected mass count Z A ≤ normalizedObjective selected mass count Z B ↔
        consensusObjective selected mass count A ≤ consensusObjective selected mass count B) := by
  sorry

theorem training_counts :
    motifCounts rowsA1 = ⟨20, 15, 15⟩ ∧
    motifCounts rowsA2 = ⟨20, 9, 1⟩ ∧
    motifCounts rowsB = ⟨20, 9, 11⟩ ∧
    motifCounts rowsA = ⟨40, 24, 16⟩ ∧
    motifCounts rowsRight = ⟨40, 18, 22⟩ ∧
    motifCounts rowsRoot = ⟨80, 42, 38⟩ := by
  sorry

theorem training_score_formulas :
    ∀ t : ℕ,
      trainedScore (motifCounts rowsRoot) t = rootScore t ∧
      trainedScore (motifCounts rowsA) t = leftScore t ∧
      trainedScore (motifCounts rowsRight) t = rightScore t ∧
      trainedScore (motifCounts rowsA1) t = hiddenScore t ∧
      trainedScore (motifCounts rowsA2) t = otherLeftScore t ∧
      trainedScore (motifCounts rowsB) t = rightLeafScore t := by
  sorry

theorem root_dominates_visible :
    ∀ t : ℕ, leftScore t < rootScore t ∧ rightScore t < rootScore t ∧
      rightLeafScore t < rootScore t ∧ otherLeftScore t < rootScore t := by
  sorry

theorem right_branch_preferred :
    ∀ t : ℕ, 0 < t → leftScore t < rightScore t := by
  sorry

theorem hidden_beats_root :
    ∀ t : ℕ, 3 ≤ t → rootScore t < hiddenScore t := by
  sorry

theorem strict_greedy_failure :
    ∀ t : ℕ, 3 ≤ t →
      earlyStopScore t = rootScore t ∧ hierarchicalScore t = rootScore t ∧
        rootScore t < hiddenScore t := by
  sorry

theorem greedy_ratio :
    ∀ t : ℕ, rootScore t / hiddenScore t = 4 * (1677 / 3136 : ℝ) ^ t := by
  sorry

theorem replicated_branch_preferred :
    ∀ k t : ℕ, 0 < k → 0 < t →
      (40 * (k : ℝ)) * replicatedLeftBase k ^ t <
        (40 * (k : ℝ)) * replicatedRightBase k ^ t := by
  sorry

theorem pair_probability_bound :
    ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q ≤ 1 → p * q ≤ 1 / 4 := by
  sorry

theorem visible_score_bound :
    ∀ (k t : ℕ) (n p q : ℝ), 0 ≤ n → n ≤ 80 * (k : ℝ) →
      0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      n * (p * q) ^ t ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t := by
  sorry

theorem fixed_k_loss_bound :
    ∀ (k R t : ℕ) (visible : ℝ), 0 < R → 4 * (k : ℝ) * R < (16 / 9 : ℝ) ^ t →
      visible ≤ 80 * (k : ℝ) * (1 / 4 : ℝ) ^ t →
      (R : ℝ) * visible < hiddenScore t := by
  sorry

theorem early_trace_subset :
    ∀ (tree : TrainingTree) (t : ℕ) (incumbent : ℝ) (c : Counts),
      c ∈ earlyVisited t incumbent tree → c ∈ greedyVisited t tree := by
  sorry

theorem copies_realize :
    ∀ k : ℕ, 0 < k → ∃ shape : CopyShape, copies shape = k := by
  sorry

theorem replicated_tree_failure :
    ∀ (shape : CopyShape) (R t : ℕ), 0 < R →
      4 * (copies shape : ℝ) * R < (16 / 9 : ℝ) ^ t →
      (leafModels (copiedBlock ⟨20, 15, 15⟩ shape)).length = copies shape ∧
      (∀ c ∈ leafModels (copiedBlock ⟨20, 15, 15⟩ shape), trainedScore c t = hiddenScore t) ∧
      (∀ c ∈ greedyVisited t (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) ∧
      (∀ c ∈ earlyVisited t 0 (replicatedFamily shape), (R : ℝ) * trainedScore c t < hiddenScore t) := by
  sorry

theorem search_invariant :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree)
      (q : List IndexTree) (S : Finset ℕ) (n b : ℕ),
      (∀ i e, 0 ≤ f i e) → Search paths f root q S n b →
      TopK (members root).toFinset S (fun i => pathMass paths (f i)) n ∧
      (∀ j, j ∈ members root ↔ j ∈ S ∨ Covered j q) ∧
      b + remainingForks q = (members root).length - 1 := by
  sorry

theorem search_cost :
    ∀ {E : Type*} (paths : Finset (List E)) (f : ℕ → E → ℝ) (root : IndexTree)
      (q : List IndexTree) (S : Finset ℕ) (n b : ℕ),
      (∀ i e, 0 ≤ f i e) → Search paths f root q S n b →
      1 + 2*b ≤ 2 * (members root).length - 1 := by
  sorry

theorem short_threshold :
    ∀ (k R t : ℕ), 2 * (Nat.log 2 (4*k*R) + 1) ≤ t →
      4 * (k : ℝ) * R < (16 / 9 : ℝ) ^ t := by
  sorry

end CertifiedSelectionChallenge
