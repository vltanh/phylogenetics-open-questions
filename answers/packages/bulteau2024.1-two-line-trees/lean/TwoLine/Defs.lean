import Mathlib

/-!
Root-to-tip ranks encode rooted caterpillars; their final two leaves are unordered.
The definitions below are finite, literal spine coordinates. The two standard
network/AAF equivalence theorems are cited in the manuscript, not added as axioms.
-/
namespace TwoLine

open Finset
variable {α : Type*} [DecidableEq α]

def Aligned (p q : α → ℕ) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, p x < p y ↔ q x < q y

def Before (p q : α → ℕ) (P : Finset α) (x y : α) : Prop :=
  ∀ z ∈ P, p z < p x ∧ p z < p y ∧ q z < q x ∧ q z < q y

/-- Exactly the common rooted-caterpillar restriction: a common ordered stem
followed by an unordered terminal cherry. -/
def Agreement (p q : α → ℕ) (A : Finset α) : Prop :=
  A.card ≤ 1 ∨ ∃ P : Finset α, ∃ x y : α,
    x ≠ y ∧ x ∉ P ∧ y ∉ P ∧ A = insert x (insert y P) ∧
    Aligned p q P ∧ Before p q P x y

/-- A non-singleton agreement component, with its terminal pair oriented only
by the first tree's ranks. -/
structure Component (p q : α → ℕ) where
  stem : Finset α
  low : α
  high : α
  tips_ne : low ≠ high
  low_fresh : low ∉ stem
  high_fresh : high ∉ stem
  tips_order : p low < p high
  stem_aligned : Aligned p q stem
  stem_before : Before p q stem low high

def Component.leaves {p q : α → ℕ} (B : Component p q) : Finset α :=
  insert B.low (insert B.high B.stem)

def Component.kept {p q : α → ℕ} (B : Component p q) : Finset α :=
  insert B.low B.stem

/-- The integer intervals are closed spans of the connecting subgraphs on the
spine. A rank h has spine parent min(h,cap), accounting for the final cherry.
Components are indexed in first-spine order. No-reversed-root-pair is the
literal two-cycle condition of the inheritance graph. -/
structure SpineForest (p q : α → ℕ) (U : Finset α) (cap k : ℕ) where
  block : Fin k → Component p q
  singles : Finset α
  leftLo : Fin k → ℕ
  leftHi : Fin k → ℕ
  rightLo : Fin k → ℕ
  rightHi : Fin k → ℕ
  left_bounds : ∀ i x, x ∈ (block i).leaves → leftLo i ≤ p x ∧ p x ≤ leftHi i
  right_bounds : ∀ i x, x ∈ (block i).leaves → rightLo i ≤ q x ∧ q x ≤ rightHi i
  left_nonempty : ∀ i, leftLo i ≤ leftHi i
  right_nonempty : ∀ i, rightLo i ≤ rightHi i
  left_root_bound : ∀ i, leftLo i ≤ cap
  right_root_bound : ∀ i, rightLo i ≤ cap
  left_order : ∀ i j, i < j → leftLo i < leftLo j
  left_disjoint : ∀ i j, i ≠ j →
    min (leftHi i) cap < leftLo j ∨ min (leftHi j) cap < leftLo i
  right_disjoint : ∀ i j, i ≠ j →
    min (rightHi i) cap < rightLo j ∨ min (rightHi j) cap < rightLo i
  no_two_cycle : ∀ i j, i < j → ¬rightLo j < rightLo i
  block_disjoint : ∀ i j, i ≠ j → Disjoint (block i).leaves (block j).leaves
  singles_disjoint : ∀ i, Disjoint singles (block i).leaves
  cover : U = singles ∪ univ.biUnion (fun i => (block i).leaves)
  components_positive : 0 < k + singles.card

def SpineForest.components {p q : α → ℕ} {U : Finset α} {cap k : ℕ}
    (F : SpineForest p q U cap k) : ℕ := k + F.singles.card

def SpineForest.cost {p q : α → ℕ} {U : Finset α} {cap k : ℕ}
    (F : SpineForest p q U cap k) : ℕ := F.components - 1

def SpineForest.kept {p q : α → ℕ} {U : Finset α} {cap k : ℕ}
    (F : SpineForest p q U cap k) : Finset α :=
  univ.biUnion (fun i => (F.block i).kept)

noncomputable def Mast (p q : α → ℕ) (U : Finset α) : ℕ := by
  classical
  exact (U.powerset.filter (Agreement p q)).sup Finset.card

end TwoLine
