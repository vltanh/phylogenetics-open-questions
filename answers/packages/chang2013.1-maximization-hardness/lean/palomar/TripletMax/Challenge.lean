import Mathlib

/-! Concrete binary trees, LCA addresses, rooted triplets, and their scores.
No theorem declarations or extra axioms occur in this file. -/

-- BEGIN SHARED DEFINITIONS
namespace TripletMax

inductive Tree where
  | leaf : ℕ → Tree
  | fork : Tree → Tree → Tree
deriving DecidableEq

def leaves : Tree → Finset ℕ
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def WellFormed : Tree → Prop
  | .leaf _ => True
  | .fork l r => WellFormed l ∧ WellFormed r ∧ Disjoint (leaves l) (leaves r)

/-- The LCA is an address in the actual recursive tree. `false` means left.
Only nonempty subsets of the tree's leaf set are used in the results. -/
def lca : Tree → Finset ℕ → List Bool
  | .leaf _, _ => []
  | .fork l r, A =>
      if A ⊆ leaves l then false :: lca l A
      else if A ⊆ leaves r then true :: lca r A
      else []

inductive Resolution where
  | ab | ac | bc
deriving DecidableEq, Fintype

def next : Resolution → Resolution
  | .ab => .ac | .ac => .bc | .bc => .ab

def prev : Resolution → Resolution
  | .ab => .bc | .ac => .ab | .bc => .ac

/-- Increasing labels give each unordered taxon triple one representation. -/
structure Triple where
  a : ℕ
  b : ℕ
  c : ℕ
  hab : a < b
  hbc : b < c
deriving DecidableEq

def Triple.labels (q : Triple) : Finset ℕ := {q.a, q.b, q.c}

def cherry (q : Triple) : Resolution → Finset ℕ
  | .ab => {q.a, q.b}
  | .ac => {q.a, q.c}
  | .bc => {q.b, q.c}

def cherryFirst (q : Triple) : Resolution → ℕ
  | .ab => q.a | .ac => q.a | .bc => q.b

def cherrySecond (q : Triple) : Resolution → ℕ
  | .ab => q.b | .ac => q.c | .bc => q.c

def outgroup (q : Triple) : Resolution → ℕ
  | .ab => q.c | .ac => q.b | .bc => q.a

/-- The induced triplet, computed from actual LCA addresses. -/
def induced (t : Tree) (q : Triple) : Resolution :=
  if lca t {q.a, q.b} ≠ lca t q.labels then .ab
  else if lca t {q.a, q.c} ≠ lca t q.labels then .ac
  else .bc

/-- LCA-mapping duplication count of the two internal gene-tree vertices.
The first summand is the cherry vertex; the second is the gene-tree root. -/
def dup (t : Tree) (q : Triple) (r : Resolution) : ℕ :=
  (if lca t (cherry q r) = lca t {cherryFirst q r} ∨
      lca t (cherry q r) = lca t {cherrySecond q r} then 1 else 0) +
  (if lca t q.labels = lca t (cherry q r) ∨
      lca t q.labels = lca t {outgroup q r} then 1 else 0)

/-- All five clusters of an actual rooted binary tree on three named leaves. -/
def tinyClusters (r : Resolution) : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1, 2},
    match r with | .ab => {0, 1} | .ac => {0, 2} | .bc => {1, 2}}

def tinyRF (r s : Resolution) : ℕ :=
  ((tinyClusters r \ tinyClusters s) ∪ (tinyClusters s \ tinyClusters r)).card

/-- Unnormalised RF distance after restriction and unary suppression. -/
def rf (t : Tree) (q : Triple) (r : Resolution) : ℕ :=
  tinyRF r (induced t q)

structure Query where
  taxa : Triple
  resolution : Resolution
deriving DecidableEq

abbrev Profile := List Query

def complement : Profile → Profile
  | [] => []
  | q :: P =>
      { q with resolution := next q.resolution } ::
      { q with resolution := prev q.resolution } :: complement P

def usedTaxa : Profile → Finset ℕ
  | [] => ∅
  | q :: P => q.taxa.labels ∪ usedTaxa P

def Present (t : Tree) (P : Profile) : Prop :=
  ∀ q ∈ P, q.taxa.labels ⊆ leaves t

def Feasible (P : Profile) (t : Tree) : Prop :=
  WellFormed t ∧ leaves t = usedTaxa P

def agreement (t : Tree) : Profile → ℕ
  | [] => 0
  | q :: P => (if q.resolution = induced t q.taxa then 1 else 0) + agreement t P

def dupTotal (t : Tree) : Profile → ℕ
  | [] => 0
  | q :: P => dup t q.taxa q.resolution + dupTotal t P

def rfTotal (t : Tree) : Profile → ℕ
  | [] => 0
  | q :: P => rf t q.taxa q.resolution + rfTotal t P

def LcaTrichotomy (ab ac bc root : List Bool) : Prop :=
  (ab ≠ root ∧ ac = root ∧ bc = root) ∨
  (ac ≠ root ∧ ab = root ∧ bc = root) ∨
  (bc ≠ root ∧ ab = root ∧ ac = root)

end TripletMax
-- END SHARED DEFINITIONS

namespace TripletMaxChallenge
open TripletMax

theorem lca_nontrivial_ne_leaf (t : Tree) (ht : WellFormed t)
    (A : Finset ℕ) (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A)
    (hab : a ≠ b) (hA : A ⊆ leaves t) : lca t A ≠ lca t {a} := by
  sorry

theorem lca_trichotomy (t : Tree) (ht : WellFormed t) (a b c : ℕ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ leaves t) (hb : b ∈ leaves t) (hc : c ∈ leaves t) :
    LcaTrichotomy (lca t {a, b}) (lca t {a, c})
      (lca t {b, c}) (lca t {a, b, c}) := by
  sorry

theorem dup_eq_mismatch (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    dup t q r = if r = induced t q then 0 else 1 := by
  sorry

theorem tinyRF_eq (r s : Resolution) : tinyRF r s = if r = s then 0 else 2 := by
  sorry

theorem rf_eq_twice_dup (t : Tree) (q : Triple) (r : Resolution)
    (ht : WellFormed t) (hq : q.labels ⊆ leaves t) :
    rf t q r = 2 * dup t q r := by
  sorry

theorem complement_length (P : Profile) : (complement P).length = 2 * P.length := by
  sorry

theorem complement_usedTaxa (P : Profile) : usedTaxa (complement P) = usedTaxa P := by
  sorry

theorem complement_taxa_predicate (P : Profile) (F : Triple → Prop) :
    (∀ q ∈ complement P, F q.taxa) ↔ ∀ q ∈ P, F q.taxa := by
  sorry

theorem common_taxon_preserved (P : Profile) (x : ℕ) :
    (∀ q ∈ complement P, x ∈ q.taxa.labels) ↔ ∀ q ∈ P, x ∈ q.taxa.labels := by
  sorry

theorem complement_dup_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    dupTotal t (complement P) = P.length + agreement t P := by
  sorry

theorem complement_rf_score (t : Tree) (P : Profile)
    (ht : WellFormed t) (hP : Present t P) :
    rfTotal t (complement P) = 2 * (P.length + agreement t P) := by
  sorry

theorem dup_decision_reduction (P : Profile) (k : ℕ) :
    (∃ t, Feasible (complement P) t ∧ P.length + k ≤ dupTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ k ≤ agreement t P) := by
  sorry

theorem rf_decision_reduction (P : Profile) (k : ℕ) :
    (∃ t, Feasible (complement P) t ∧ 2 * (P.length + k) ≤ rfTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ k ≤ agreement t P) := by
  sorry

theorem restricted_dup_decision_reduction (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧ P.length + k ≤ dupTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  sorry

theorem restricted_rf_decision_reduction (P : Profile) (k : ℕ) (K : Tree → Prop) :
    (∃ t, Feasible (complement P) t ∧ K t ∧ 2 * (P.length + k) ≤ rfTotal t (complement P)) ↔
    (∃ t, Feasible P t ∧ K t ∧ k ≤ agreement t P) := by
  sorry

theorem dup_order_iff (P : Profile) (s t : Tree)
    (hs : Feasible P s) (ht : Feasible P t) :
    dupTotal s (complement P) ≤ dupTotal t (complement P) ↔
      agreement s P ≤ agreement t P := by
  sorry

theorem exact_dup_gap (P : Profile) (s t : Tree)
    (hs : Feasible P s) (ht : Feasible P t) :
    dupTotal s (complement P) - dupTotal t (complement P) =
      agreement s P - agreement t P := by
  sorry

theorem complement_block_count (P : Profile) (q : Triple) :
    ((complement P).map Query.taxa).count q = 2 * (P.map Query.taxa).count q := by
  sorry

theorem combined_score (t : Tree) (P : Profile) (a b : ℕ) (h : Feasible P t) :
    a * dupTotal t (complement P) + b * rfTotal t (complement P) =
      (a + 2 * b) * (P.length + agreement t P) := by
  sorry

theorem combined_order_iff (P : Profile) (s t : Tree) (a b : ℕ)
    (hc : 0 < a + 2 * b) (hs : Feasible P s) (ht : Feasible P t) :
    a * dupTotal s (complement P) + b * rfTotal s (complement P) ≤
      a * dupTotal t (complement P) + b * rfTotal t (complement P) ↔
      agreement s P ≤ agreement t P := by
  sorry

theorem l_reduction_bounds_general (m C c d : ℕ) (hbound : m ≤ d * C) :
    m + C ≤ (d + 1) * C ∧ (m + C) - (m + c) = C - c := by
  sorry

theorem approximation_transfer_general (m C c ε d : ℚ)
    (hε : 0 ≤ ε) (hbound : m ≤ d * C)
    (happrox : (1 - ε) * (m + C) ≤ m + c) :
    (1 - (d + 1) * ε) * C ≤ c := by
  sorry

theorem l_reduction_bounds (m C c : ℕ) (hthird : m ≤ 3 * C) :
    m + C ≤ 4 * C ∧ (m + C) - (m + c) = C - c := by
  sorry

theorem approximation_transfer (m C c ε : ℚ)
    (hε : 0 ≤ ε) (hthird : m ≤ 3 * C)
    (happrox : (1 - ε) * (m + C) ≤ m + c) :
    (1 - 4 * ε) * C ≤ c := by
  sorry

end TripletMaxChallenge
