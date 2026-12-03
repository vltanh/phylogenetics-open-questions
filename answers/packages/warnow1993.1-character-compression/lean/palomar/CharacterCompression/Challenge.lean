module

public import Mathlib

@[expose] public section

namespace CharacterCompression

/-- A binary tree on n taxa has 2n−2 vertices. The labelled leaves are its degree-one vertices. -/
structure Tree (n : ℕ) where
  graph : SimpleGraph (Fin (2 * n - 2))
  isTree : graph.IsTree
  leaf : Fin n ↪ Fin (2 * n - 2)
  leaf_iff (v : Fin (2 * n - 2)) :
    v ∈ Set.range leaf ↔ Set.ncard {w | graph.Adj v w} = 1
  internal_degree (v : Fin (2 * n - 2)) :
    v ∉ Set.range leaf → Set.ncard {w | graph.Adj v w} = 3

abbrev Character (n r : ℕ) := Fin n → Fin r

abbrev Quartet (n : ℕ) := Fin 4 ↪ Fin n

/-- Membership in the support of the unique simple path between the two vertices. -/
def OnPath {n : ℕ} (T : Tree n) (a b v : Fin (2 * n - 2)) : Prop :=
  ∃ p : T.graph.Walk a b, p.IsPath ∧ v ∈ p.support

def Displays {n : ℕ} (T : Tree n) (q : Quartet n) : Prop :=
  ∀ v, ¬ (OnPath T (T.leaf (q 0)) (T.leaf (q 1)) v ∧
    OnPath T (T.leaf (q 2)) (T.leaf (q 3)) v)

/-- A connected state extension uses only observed states of the character. -/
def Convex {n r : ℕ} (T : Tree n) (c : Character n r) : Prop :=
  ∃ state : Fin (2 * n - 2) → Fin r,
    (∀ i, state (T.leaf i) = c i) ∧
    (∀ v, ∃ i, c i = state v) ∧
    (∀ a b v, state a = state b → OnPath T a b v → state v = state a)

def PerfectFor {n k r : ℕ} (T : Tree n) (data : Fin k → Character n r)
    (cols : Finset (Fin k)) : Prop :=
  ∀ i ∈ cols, Convex T (data i)

/-- Each occupied state has its least labelled leaf as representative. -/
def IsRepresentative {n r : ℕ} (c : Character n r) (a : Fin n) : Prop :=
  ∀ b, c b = c a → a ≤ b

def StarQuartet {n r : ℕ} (c : Character n r) (q : Quartet n) : Prop :=
  IsRepresentative c (q 0) ∧ IsRepresentative c (q 2) ∧
    c (q 0) = c (q 1) ∧ c (q 2) = c (q 3) ∧ c (q 0) ≠ c (q 2)

/-- Unordered pairs of non-root leaves, stored in increasing order. -/
abbrev PairCoord {n : ℕ} (root : Fin n) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ≠ root ∧ p.2 ≠ root}

abbrev CoordSpace {n : ℕ} (root : Fin n) := PairCoord root → ZMod 2

noncomputable def pairFunctional {n : ℕ} (root a b : Fin n) :
    CoordSpace root →ₗ[ZMod 2] ZMod 2 :=
  if h : min a b < max a b ∧ min a b ≠ root ∧ max a b ≠ root then
    LinearMap.proj (⟨(min a b, max a b), h⟩ : PairCoord root)
  else 0

noncomputable def QuartetEquation {n : ℕ} (root : Fin n) (q : Quartet n) :
    CoordSpace root →ₗ[ZMod 2] ZMod 2 :=
  pairFunctional root (q 0) (q 2) + pairFunctional root (q 0) (q 3) +
    pairFunctional root (q 1) (q 2) + pairFunctional root (q 1) (q 3)

/-- S is the side of a single edge cut opposite the root leaf. -/
def IsEdgeSide {n : ℕ} (T : Tree n) (root : Fin n) (S : Finset (Fin (2 * n - 2))) :
    Prop :=
  T.leaf root ∉ S ∧
    ∃ a ∈ S, ∃ b ∉ S, T.graph.Adj a b ∧
      ∀ x ∈ S, ∀ y ∉ S, T.graph.Adj x y → x = a ∧ y = b

def EdgeVector {n : ℕ} (T : Tree n) (root : Fin n)
    (S : Finset (Fin (2 * n - 2))) : CoordSpace root :=
  fun p => if T.leaf p.val.1 ∈ S ∧ T.leaf p.val.2 ∈ S then 1 else 0

def EdgeVectors {n : ℕ} (T : Tree n) (root : Fin n) : Set (CoordSpace root) :=
  {z | ∃ S, IsEdgeSide T root S ∧ z = EdgeVector T root S}

/-- Unit-cost stage counts from the direct-address and kernel-tableau algorithm.
The final summand is the cited decision solver's work bound for the retained columns. -/
def WorkBound (n k r retained : ℕ) : ℕ :=
  n ^ 2 * k + n ^ 4 + n ^ 4 * Nat.choose (n - 1) 2 +
    (Nat.choose (n - 1) 2) ^ 3 + n ^ 2 * retained + 4 ^ r * n * retained ^ 2

end CharacterCompression

namespace CharacterCompressionChallenge

open CharacterCompression

/-- Lemma 1, representative leaf paths suffice for convexity. -/
theorem star_criterion {n r : ℕ} (T : Tree n) (c : Character n r) :
    Convex T c ↔ ∀ q, StarQuartet c q → Displays T q := by
  sorry

/-- Lemma 1, the ordered quartet tuples use two of at most n representative paths. -/
theorem star_quartet_count {n r : ℕ} (c : Character n r) :
    Set.ncard {q | StarQuartet c q} ≤ n ^ 2 := by
  sorry

/-- Lemma 2, quartet display is annihilation of every rooted edge vector. -/
theorem edge_evaluation {n : ℕ} (T : Tree n) (root : Fin n) (q : Quartet n) :
    Displays T q ↔ ∀ z ∈ EdgeVectors T root, QuartetEquation root q z = 0 := by
  sorry

/-- Lemma 2, the edge vectors entering internal vertices form a basis. -/
theorem edge_rank {n : ℕ} (hn : 4 ≤ n) (T : Tree n) (root : Fin n) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (EdgeVectors T root)) = n - 2 := by
  sorry

/-- Theorem 3, compression preserves exactly all binary perfect phylogenies. -/
theorem retain_characters {n k r : ℕ} (hn : 4 ≤ n) (data : Fin k → Character n r) :
    ∃ cols : Finset (Fin k),
      cols.card ≤ Nat.choose (n - 2) 2 + 1 ∧
      ((∃ T : Tree n, PerfectFor T data Finset.univ) →
        cols.card ≤ Nat.choose (n - 2) 2) ∧
      ∀ T : Tree n, PerfectFor T data Finset.univ ↔ PerfectFor T data cols := by
  sorry

/-- Theorem 4, upper bound on the bookkept stage counts of the composed algorithm. -/
theorem work_bound {n k r retained : ℕ} (hn : 4 ≤ n)
    (hr : retained ≤ Nat.choose (n - 2) 2 + 1) :
    WorkBound n k r retained ≤ 5 * (n ^ 2 * k + n ^ 6 + 4 ^ r * n ^ 5) := by
  sorry

/-- Theorem 4, the same bound has the conjectured form in the long-alignment regime. -/
theorem long_alignment_bound {n k r retained : ℕ} (hn : 4 ≤ n) (hk : n ^ 4 ≤ k)
    (hr : retained ≤ Nat.choose (n - 2) 2 + 1) :
    WorkBound n k r retained ≤ 15 * (4 ^ r * n ^ 2 * k) := by
  sorry

end CharacterCompressionChallenge
