module
public import Mathlib

@[expose] public section
namespace DepthMin

inductive BinaryTree
  | leaf
  | join (left right : BinaryTree)
  deriving DecidableEq

def BinaryTree.perfect : ℕ → BinaryTree
  | 0 => .leaf
  | h+1 => .join (.perfect h) (.perfect h)

def BinaryTree.depths : BinaryTree → List ℕ
  | .leaf => [0]
  | .join a b => (a.depths ++ b.depths).map Nat.succ

def BinaryTree.height : BinaryTree → ℕ
  | .leaf => 0
  | .join a b => max a.height b.height + 1

def BinaryTree.leaves (t : BinaryTree) : ℕ := t.depths.length

theorem leaves_positive (t : BinaryTree) : 0 < t.leaves := by
  sorry

/-- The exact binary Kraft mass, measured in slots at level h. -/
theorem kraft_mass (t : BinaryTree) (h : ℕ) (bound : t.height ≤ h) :
    (t.depths.map (fun d => (2 : ℕ)^(h-d))).sum = 2^h := by
  sorry

/-- A full binary tree with a common leaf depth is the corresponding perfect tree. -/
theorem common_depth_iff_perfect (t : BinaryTree) (h : ℕ) :
    (∀ d ∈ t.depths, d = h) ↔ t = .perfect h := by
  sorry

theorem perfect_leaves (h : ℕ) : (BinaryTree.perfect h).leaves = 2^h := by
  sorry

/-- The ordered-pair sum is twice the integer variance numerator. -/
theorem variance_pairwise {α : Type} (s : Finset α) (x w : α → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i - x j)^2) =
      2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * x i^2) - (∑ i ∈ s, w i * x i)^2) := by
  sorry

/-- Zero pairwise depth dispersion is exactly a common depth. The normalized
leaf-depth variance is this pairwise sum divided by twice the square of the leaf count. -/
def depthDispersion (depths : List ℕ) : ℤ :=
  ∑ a ∈ depths.toFinset, ∑ b ∈ depths.toFinset,
    (depths.count a : ℤ) * depths.count b * ((a : ℤ) - b)^2

theorem zero_dispersion_iff (depths : List ℕ) :
    depthDispersion depths = 0 ↔ ∀ a ∈ depths, ∀ b ∈ depths, a = b := by
  sorry

/-- The perfect tree is the unique zero-variance binary tree at its leaf count. -/
theorem zero_variance_at_power (t : BinaryTree) (h : ℕ)
    (count : t.leaves = 2^h) : depthDispersion t.depths = 0 ↔ t = .perfect h := by
  sorry


open scoped BigOperators

/-- A height and the distinct exceptional deficits below its top two levels. -/
structure Candidate where
  height : ℕ
  offsets : List ℕ
  deriving DecidableEq

def Candidate.capacity (t : Candidate) : ℤ :=
  (2 : ℤ)^t.height - (t.offsets.map fun r => (2 : ℤ)^r - 1).sum

def Candidate.offsetSum (t : Candidate) : ℤ :=
  (t.offsets.map Int.ofNat).sum

def Candidate.offsetSquare (t : Candidate) : ℤ :=
  (t.offsets.map fun r => (r : ℤ)^2).sum

def Candidate.penultimate (t : Candidate) (n : ℤ) : ℤ := t.capacity - n

def Candidate.deepest (t : Candidate) (n : ℤ) : ℤ :=
  2*n - t.capacity - t.offsets.length

def Candidate.feasible (t : Candidate) (n : ℤ) : Prop :=
  0 ≤ t.penultimate n ∧ 0 < t.deepest n

instance (t : Candidate) (n : ℤ) : Decidable (t.feasible n) :=
  inferInstanceAs (Decidable (0 ≤ t.penultimate n ∧ 0 < t.deepest n))

def Candidate.slope (t : Candidate) : ℤ := 3*t.capacity + t.offsetSquare + 2*t.offsetSum

def Candidate.intercept (t : Candidate) : ℤ := (t.capacity + t.offsetSum)^2

def Candidate.score (t : Candidate) (n : ℤ) : ℤ := t.slope*n - t.intercept - 2*n^2

def Candidate.deficitScore (t : Candidate) (n : ℤ) : ℤ :=
  n*(t.penultimate n + t.offsetSquare) - (t.penultimate n + t.offsetSum)^2

/-- Kraft's identity and the leaf count recover the two remaining multiplicities. -/
theorem remaining_multiplicities (t : Candidate) (n u v : ℤ)
    (leaves : u + v + t.offsets.length = n)
    (kraft : 2*u + v + t.offsets.length = t.capacity) :
    u = t.penultimate n ∧ v = t.deepest n := by
  sorry

theorem feasibility_interval (t : Candidate) (n : ℤ) :
    t.feasible n ↔ (t.capacity + t.offsets.length) / 2 + 1 ≤ n ∧ n ≤ t.capacity := by
  sorry

theorem affine_score (t : Candidate) (n : ℤ) : t.deficitScore n = t.score n := by
  sorry

theorem strict_competitor (s t : Candidate) (n : ℤ) :
    s.score n < t.score n ↔ (s.slope - t.slope)*n < s.intercept - t.intercept := by
  sorry

/-- Integer half-lines cut out every strictly better affine competitor. -/
theorem competitor_halfline (a b n : ℤ) :
    a*n < b ↔
      if 0 < a then n ≤ (b-1)/a
      else if a < 0 then (-b)/(-a)+1 ≤ n
      else 0 < b := by
  sorry

/-- The list keeps every feasible type whose score has no strict competitor. -/
def activeTypes (types : List Candidate) (n : ℤ) : List Candidate :=
  types.filter fun t => decide (t.feasible n) &&
    types.all (fun s => !decide (s.feasible n ∧ s.score n < t.score n))

theorem active_types_spec (types : List Candidate) (n : ℤ) (t : Candidate) :
    t ∈ activeTypes types n ↔ t ∈ types ∧ t.feasible n ∧
      ∀ s ∈ types, s.feasible n → t.score n ≤ s.score n := by
  sorry

theorem least_type_exists (types : List Candidate) (n : ℤ)
    (h : ∃ t ∈ types, t.feasible n) : activeTypes types n ≠ [] := by
  sorry

/-- No tied type is lost when pruning at a strict competitor boundary. -/
theorem active_types_tie (types : List Candidate) (n : ℤ) (a b : Candidate)
    (ha : a ∈ activeTypes types n) (hb : b ∈ types) (hf : b.feasible n) :
    b ∈ activeTypes types n ↔ b.score n = a.score n := by
  sorry

/-- Enumerate all subsets of the given list, keeping its input order within them. -/
def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | x :: xs => let tail := subsets xs; tail ++ tail.map (x :: ·)

def typesInBlock (m : ℕ) : List Candidate :=
  [m+1, m+2].flatMap fun h =>
    (subsets (List.range' 5 (h-6))).map fun offsets => ⟨h, offsets⟩

theorem minimum_184_active :
    (activeTypes (typesInBlock 7) 184).map
      (fun t => (t.height, t.offsets, t.penultimate 184, t.deepest 184, t.score 184)) =
        [(8, [6], 9, 174, 8055)] := by
  sorry


/-- One site can be plain or marked. Each higher level consists of an
unordered pair of patterns below the two interchangeable daughters. -/
def MarkedPattern : ℕ → Type
  | 0 => Bool
  | h+1 => Sym2 (MarkedPattern h)

noncomputable instance (h : ℕ) : Fintype (MarkedPattern h) := by
  classical
  induction h with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ h ih =>
    letI : Fintype (MarkedPattern h) := ih
    exact inferInstanceAs (Fintype (Sym2 (MarkedPattern h)))

def markWeight : (h : ℕ) → MarkedPattern h → ℕ
  | 0, b => b.toNat
  | h+1, ab => Sym2.lift ⟨fun x y => markWeight h x + markWeight h y,
      fun _ _ => Nat.add_comm _ _⟩ ab

theorem marks_at_root (h : ℕ) (left right : MarkedPattern h) :
    markWeight (h+1) (Sym2.mk left right) = markWeight h left + markWeight h right := by
  sorry

/-- Root pairs whose unordered daughter profiles are the requested pair. -/
def profilePair {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a b : β) : Finset (Sym2 α) :=
  trees.sym2.filter (fun children => children.map profile = Sym2.mk a b)

/-- An equal-profile root fiber consists of unordered pairs with repetition. -/
theorem equal_profile_root_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a : β) :
    (profilePair trees profile a a).card =
      ((trees.filter (fun t => profile t = a)).card+1).choose 2 := by
  sorry

/-- For distinct profiles the children are distinguished by their profiles. -/
theorem distinct_profile_root_count {α β : Type} [DecidableEq α] [DecidableEq β]
    (trees : Finset α) (profile : α → β) (a b : β) (hab : a ≠ b) :
    (profilePair trees profile a b).card =
      (trees.filter (fun t => profile t = a)).card * (trees.filter (fun t => profile t = b)).card := by
  sorry

def nextMarkRow (k : ℕ) (previous : List ℕ) : List ℕ :=
  (List.range (k+1)).map fun j =>
    ((List.range (j+1)).foldl
      (fun n i => n + (previous.getD i 0) * (previous.getD (j-i) 0)) 0 +
      if j % 2 = 0 then previous.getD (j/2) 0 else 0) / 2

/-- Burnside's two-daughter recurrence, truncated to at most k marked sites. -/
def markRow (k h : ℕ) : List ℕ :=
  Nat.rec ((List.range (k+1)).map (fun j => if j ≤ 1 then 1 else 0))
    (fun _ previous => nextMarkRow k previous) h

/-- The depth-two leaf distinguishes one height-five subtree, leaving an
unordered height-six pair of the other two. -/
def firstNonbalancedCount : ℕ :=
  let left := markRow 9 5
  let right := markRow 9 6
  (List.range 10).foldl (fun n i => n + (left.getD i 0) * (right.getD (9-i) 0)) 0

theorem marking_example_184 : firstNonbalancedCount = 26463 := by
  sorry

end DepthMin
