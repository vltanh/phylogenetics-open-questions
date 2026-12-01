module
public import Mathlib
@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace NelpRecognition

open scoped BigOperators

/-- Spine vertices `0,...,n`, followed by `n` private leaves and two terminal leaves. -/
abbrev Vertex (n : ℕ) := Sum (Fin (n + 1)) (Fin (n + 2))

def root (n : ℕ) : Vertex n := .inl ⟨0, Nat.zero_lt_succ n⟩
def terminal (n : ℕ) : Vertex n := .inr ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩

/-- The literal rooted binary caterpillar adjacency list. -/
def children {n : ℕ} : Vertex n → Finset (Vertex n)
  | .inr _ => ∅
  | .inl i =>
      if h : i.val < n then
        {.inl ⟨i.val + 1, Nat.succ_lt_succ h⟩, .inr ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩}
      else
        {.inr ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩, .inr ⟨n + 1, Nat.lt_succ_self (n + 1)⟩}

/-- The unique incoming neighbour of each nonroot vertex. -/
def parent {n : ℕ} : Vertex n → Option (Vertex n)
  | .inl i => if h : i.val = 0 then none else some (.inl ⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩)
  | .inr j => some (.inl ⟨min j.val n, (Nat.min_le_right j.val n).trans_lt (Nat.lt_succ_self n)⟩)

def rank {n : ℕ} : Vertex n → ℕ
  | .inl i => i.val
  | .inr _ => n + 1

/-- Number of variable spine edges preceding a vertex. -/
def depth {n : ℕ} : Vertex n → ℕ
  | .inl i => i.val
  | .inr j => min j.val n

def Ancestor {n : ℕ} : Vertex n → Vertex n → Prop
  | .inl i, .inl j => i.val ≤ j.val
  | .inl i, .inr j => i.val ≤ min j.val n
  | .inr i, .inr j => i = j
  | .inr _, .inl _ => False

def spineIndices {n : ℕ} (u v : Vertex n) : Finset (Fin n) :=
  Finset.univ.filter fun i => depth u ≤ i.val ∧ i.val < depth v

def edgeCount {n : ℕ} (u v : Vertex n) : ℕ :=
  depth v - depth u + match u, v with
    | .inl _, .inr _ => 1
    | _, _ => 0

/-- An exact representation of a weighted directed path in the caterpillar: its
    unique underlying route and the spine edges taking their second length. -/
structure WeightedPath (n : ℕ) where
  source : Vertex n
  target : Vertex n
  reachable : Ancestor source target
  selected : Finset (Fin n)
  selected_valid : selected ⊆ spineIndices source target

def subsetWeight {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, a i

def pathLength {n : ℕ} (a : Fin n → ℕ) (p : WeightedPath n) : ℕ :=
  edgeCount p.source p.target + subsetWeight a p.selected

/-- Pardi--Scornavacca NELP, on the explicitly represented caterpillar paths.
    For the graph interpretation assume `0 < a i`: the two edge lengths are
    then distinct positive numbers `1` and `1 + a i`. -/
def NELP {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ p q : WeightedPath n, p.source = q.source → p.target = q.target →
    pathLength a p = pathLength a q → p = q

def terminalPath {n : ℕ} (s : Finset (Fin n)) : WeightedPath n where
  source := root n
  target := terminal n
  reachable := by simp [Ancestor, root, terminal]
  selected := s
  selected_valid := by
    intro i hi
    simp [spineIndices, depth, root, terminal, i.isLt]

def SubsetCollision {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ s t : Finset (Fin n), s ≠ t ∧ subsetWeight a s = subsetWeight a t

def EqualSubsetSum {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∃ s t : Finset (Fin n), s.Nonempty ∧ t.Nonempty ∧ Disjoint s t ∧
    subsetWeight a s = subsetWeight a t

abbrev Arc (α : Type*) := α × α × ℕ

/-- Explicit lists of weighted directed arcs. In a DAG, every valid walk is a
    directed path, because repeated vertices would give a directed cycle. -/
def walkValid {α : Type*} (E : α → α → ℕ → Prop) : α → α → List (Arc α) → Prop
  | s, t, [] => s = t
  | s, t, (u, v, w) :: es => u = s ∧ E u v w ∧ walkValid E v t es

def walkLength {α : Type*} : List (Arc α) → ℕ
  | [] => 0
  | (_, _, w) :: es => w + walkLength es

def RootReachable {α : Type*} (E : α → α → ℕ → Prop) (r : α) : Prop :=
  ∀ v, ∃ p, walkValid E r v p

def WalkNELP {α : Type*} (E : α → α → ℕ → Prop) : Prop :=
  ∀ s t p q, walkValid E s t p → walkValid E s t q →
    walkLength p = walkLength q → p = q

def RootWalkNELP {α : Type*} (E : α → α → ℕ → Prop) (r : α) : Prop :=
  ∀ t p q, walkValid E r t p → walkValid E r t q →
    walkLength p = walkLength q → p = q

/-- A histogram which counts multiplicities, not merely attainable lengths. -/
def histogram : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, d => (if x = d then 1 else 0) + histogram xs d

def baseWeights (v : ℕ) : List ℕ := if v = 0 then [0] else []
def baseCount (v d : ℕ) : ℕ := if v = 0 ∧ d = 0 then 1 else 0

/-- Incoming arc options `(predecessor, positive length)`. Distinct options are
    listed once. Vertex 0 is the root; topological order means predecessor < v. -/
abbrev Incoming := ℕ → List (ℕ × ℕ)

def Ordered (ins : Incoming) : Prop := ∀ v e, e ∈ ins v → e.1 < v

/-- The multiset of lengths of root walks of at most `fuel` arcs, as a list.
    Equal values stay repeated and therefore retain different walk witnesses. -/
def pathWeights (ins : Incoming) : ℕ → ℕ → List ℕ
  | 0, v => baseWeights v
  | fuel + 1, v => baseWeights v ++
      (ins v).flatMap fun e => (pathWeights ins fuel e.1).map fun d => d + e.2

def contributions (f : ℕ → ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | e :: es, d => (if e.2 ≤ d then f e.1 (d - e.2) else 0) + contributions f es d

def cap (x : ℕ) : ℕ := min 2 x

def cappedContributions (f : ℕ → ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | e :: es, d => cap ((if e.2 ≤ d then f e.1 (d - e.2) else 0) +
      cappedContributions f es d)

/-- Saturated path-count recurrence, retaining only counts 0, 1 and >=2. -/
def cappedCount (ins : Incoming) : ℕ → ℕ → ℕ → ℕ
  | 0, v, d => baseCount v d
  | fuel + 1, v, d => cap (baseCount v d +
      cappedContributions (cappedCount ins fuel) (ins v) d)

end NelpRecognition
-- END SHARED DEFINITIONS

namespace NelpRecognitionChallenge
open NelpRecognition
open scoped BigOperators

theorem vertex_count (n : ℕ) : Fintype.card (Vertex n) = 2 * n + 3 := by
  sorry

theorem spine_has_two_children {n : ℕ} (i : Fin (n + 1)) :
    (children (.inl i : Vertex n)).card = 2 := by
  sorry

theorem leaf_has_no_children {n : ℕ} (i : Fin (n + 2)) :
    children (.inr i : Vertex n) = ∅ := by
  sorry

theorem child_rank_increases {n : ℕ} {u v : Vertex n} (h : v ∈ children u) :
    rank u < rank v := by
  sorry

theorem parent_none_iff_root {n : ℕ} (v : Vertex n) :
    parent v = none ↔ v = root n := by
  sorry

theorem children_iff_parent {n : ℕ} (u v : Vertex n) :
    v ∈ children u ↔ parent v = some u := by
  sorry

theorem terminal_path_length {n : ℕ} (a : Fin n → ℕ) (s : Finset (Fin n)) :
    pathLength a (terminalPath s) = n + 1 + subsetWeight a s := by
  sorry

theorem nelp_iff_subsetWeight_injective {n : ℕ} (a : Fin n → ℕ) :
    NELP a ↔ Function.Injective (subsetWeight a) := by
  sorry

theorem not_nelp_iff_subsetCollision {n : ℕ} (a : Fin n → ℕ) :
    ¬NELP a ↔ SubsetCollision a := by
  sorry

theorem collision_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : SubsetCollision a ↔ EqualSubsetSum a := by
  sorry

theorem not_nelp_iff_equalSubsetSum {n : ℕ} (a : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) : ¬NELP a ↔ EqualSubsetSum a := by
  sorry

theorem nelp_total_increment_bound {n : ℕ} (a : Fin n → ℕ) (h : NELP a) :
    2 ^ n ≤ (∑ i, a i) + 1 := by
  sorry

theorem root_only_iff {α : Type*} (E : α → α → ℕ → Prop) (r : α)
    (hr : RootReachable E r) : WalkNELP E ↔ RootWalkNELP E r := by
  sorry

theorem histogram_recurrence (ins : Incoming) (fuel v d : ℕ) :
    histogram (pathWeights ins (fuel + 1) v) d = baseCount v d +
      contributions (fun u t => histogram (pathWeights ins fuel u) t) (ins v) d := by
  sorry

theorem cappedCount_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = cap (histogram (pathWeights ins fuel v) d) := by
  sorry

theorem collision_test_correct (ins : Incoming) (fuel v d : ℕ) :
    cappedCount ins fuel v d = 2 ↔ 2 ≤ histogram (pathWeights ins fuel v) d := by
  sorry

theorem pathWeights_complete (ins : Incoming) (h : Ordered ins) (fuel v : ℕ)
    (hv : v ≤ fuel) : pathWeights ins fuel v = pathWeights ins v v := by
  sorry

theorem pathWeights_length_bound (ins : Incoming) (W : ℕ)
    (hw : ∀ v e, e ∈ ins v → e.2 ≤ W) (fuel v d : ℕ)
    (hd : d ∈ pathWeights ins fuel v) : d ≤ fuel * W := by
  sorry

end NelpRecognitionChallenge
