import Mathlib

/-! Independent statement environment.
Only the eight declared targets have intentional proof holes. -/

-- BEGIN SHARED DEFINITIONS
namespace MSSPareto

abbrev Taxon := Fin 6
abbrev Mask := Fin 64
abbrev Family := Finset Mask
abbrev Pair := Fin 7 × Fin 7

def union (A B : Mask) : Mask :=
  ⟨(A.val ||| B.val) % 64, Nat.mod_lt _ (by decide)⟩

def singleton (a : Taxon) : Mask :=
  ⟨2 ^ a.val % 64, Nat.mod_lt _ (by decide)⟩

def has (A : Mask) (a : Nat) : Bool := ((A.val >>> a) &&& 1) == 1

def disjoint (A B : Mask) : Bool := (A.val &&& B.val) == 0

def Nontrivial (A : Mask) : Prop :=
  A ∉ ([0, 1, 2, 4, 8, 16, 32, 63] : List Mask)

instance (A : Mask) : Decidable (Nontrivial A) :=
  inferInstanceAs (Decidable (A ∉ _))

def joinFamily (keep : Bool) (A B : Mask) (H K : Family) : Family :=
  H ∪ K ∪ if keep = true ∧ Nontrivial (union A B) then {union A B} else ∅

inductive Tree where
  | leaf : Taxon → Tree
  | fork : Bool → Tree → Tree → Tree
  deriving DecidableEq, Repr

@[simp] def leaves : Tree → Mask
  | .leaf a => singleton a
  | .fork _ l r => union (leaves l) (leaves r)

@[simp] def clusters : Tree → Family
  | .leaf _ => ∅
  | .fork keep l r => joinFamily keep (leaves l) (leaves r) (clusters l) (clusters r)

/-- Every ingroup label occurs at most once; there are no empty children. -/
@[simp] def Valid : Tree → Prop
  | .leaf _ => True
  | .fork _ l r => Valid l ∧ Valid r ∧ disjoint (leaves l) (leaves r) = true

def validDecidable : (t : Tree) → Decidable (Valid t)
  | .leaf _ => isTrue True.intro
  | .fork _ l r => by
    letI := validDecidable l
    letI := validDecidable r
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (t : Tree) : Decidable (Valid t) := validDecidable t

def Candidate (t : Tree) : Prop := Valid t ∧ leaves t = 63
instance (t : Tree) : Decidable (Candidate t) := inferInstanceAs (Decidable (_ ∧ _))

/-- Each pair is included once. -/
def pairs : List Pair :=
  ((List.finRange 7).flatMap fun a => (List.finRange 7).map fun b => (a,b)).filter
    (fun p => decide (p.1 < p.2))

def pairDistance (H : Family) (p : Pair) : Nat :=
  2 + (H.filter fun A => has A p.1.val ≠ has A p.2.val).card

def l1 (H K : Family) : Nat :=
  (pairs.map fun p => Nat.dist (pairDistance H p) (pairDistance K p)).sum

def rootedPairs : List Pair := pairs.filter (fun p => decide (p.2.val < 6))

def rootedL1 (H K : Family) : Nat :=
  (rootedPairs.map fun p => Nat.dist (pairDistance H p) (pairDistance K p)).sum

def Displays (H : Family) (a b c : Taxon) : Prop :=
  ∃ A ∈ H, has A a.val = true ∧ has A b.val = true ∧ has A c.val = false

instance (H : Family) (a b c : Taxon) : Decidable (Displays H a b c) :=
  inferInstanceAs (Decidable (∃ A ∈ H, _ ∧ _ ∧ _))

def inputA : Tree :=
  .fork true (.fork true (.fork true (.leaf 0)
    (.fork true (.fork true (.leaf 1) (.leaf 5)) (.leaf 3))) (.leaf 2)) (.leaf 4)

def inputB : Tree :=
  .fork true (.fork true (.fork true (.fork true (.leaf 0) (.leaf 1))
    (.fork true (.leaf 2) (.leaf 3))) (.leaf 5)) (.leaf 4)

def inputC : Tree :=
  .fork true (.fork true (.leaf 0)
    (.fork true (.fork true (.fork true (.leaf 1) (.leaf 3)) (.leaf 4)) (.leaf 5)))
    (.leaf 2)

def witness : Tree :=
  .fork true (.fork true (.fork true (.fork true (.leaf 0) (.leaf 2))
    (.fork true (.leaf 1) (.leaf 3))) (.leaf 5)) (.leaf 4)

def rival : Tree :=
  .fork true (.fork true (.fork true (.leaf 0) (.leaf 2))
    (.fork true (.fork true (.leaf 1) (.leaf 3)) (.leaf 5))) (.leaf 4)

def target : Family := {5, 10, 15, 47}

def costA (H : Family) : Nat := l1 H (clusters inputA)
def costB (H : Family) : Nat := l1 H (clusters inputB)
def costC (H : Family) : Nat := l1 H (clusters inputC)
def score (H : Family) : Nat := costA H + costB H + costC H

def rootedScore (H : Family) : Nat :=
  rootedL1 H (clusters inputA) + rootedL1 H (clusters inputB) +
    rootedL1 H (clusters inputC)

def weightedScore (a b c : ℝ) (H : Family) : ℝ :=
  a * costA H + b * costB H + c * costC H

def f₁ (a b c : ℝ) : ℝ := 4*a + 11*b - 12*c
def f₂ (a b c : ℝ) : ℝ := -3*a + 6*b - 2*c
def f₃ (a b c : ℝ) : ℝ := -11*a + 9*b + 3*c
def f₄ (a b c : ℝ) : ℝ := 2*a - 4*b + 3*c

def InCone (a b c : ℝ) : Prop :=
  0 ≤ f₁ a b c ∧ 0 ≤ f₂ a b c ∧ 0 ≤ f₃ a b c ∧ 0 ≤ f₄ a b c

def InsideCone (a b c : ℝ) : Prop :=
  0 < f₁ a b c ∧ 0 < f₂ a b c ∧ 0 < f₃ a b c ∧ 0 < f₄ a b c

def IsMinimizer (a b c : ℝ) : Prop :=
  ∀ t : Tree, Candidate t → weightedScore a b c target ≤ weightedScore a b c (clusters t)

def IsUniqueMinimizer (a b c : ℝ) : Prop :=
  ∀ t : Tree, Candidate t → clusters t ≠ target →
    weightedScore a b c target < weightedScore a b c (clusters t)

def CommonOptimalClade (A : Mask) : Prop :=
  ∀ t : Tree, Candidate t → score (clusters t) = 54 → A ∈ clusters t

def StarDisplays (a b c : Taxon) : Prop :=
  ∃ A : Mask, CommonOptimalClade A ∧
    has A a.val = true ∧ has A b.val = true ∧ has A c.val = false

end MSSPareto
-- END SHARED DEFINITIONS

namespace MSSParetoChallenge
open MSSPareto

theorem all_tree_gap (t : Tree) (ht : Candidate t) :
    clusters t = target ∨ 56 ≤ score (clusters t) := by
  sorry

theorem exact_optimizer (t : Tree) (ht : Candidate t) :
    54 ≤ score (clusters t) ∧
      (score (clusters t) = 54 ↔ clusters t = target) := by
  sorry

theorem pareto_counterexample :
    Candidate inputA ∧ Candidate inputB ∧ Candidate inputC ∧ Candidate witness ∧
    Displays (clusters inputA) 0 1 2 ∧ Displays (clusters inputB) 0 1 2 ∧
    Displays (clusters inputC) 0 1 2 ∧
    score (clusters witness) = 54 ∧ Displays (clusters witness) 0 2 1 ∧
    (∀ t : Tree, Candidate t →
      (score (clusters t) = 54 ↔ clusters t = clusters witness)) := by
  sorry

theorem starred_counterexample : StarDisplays 0 2 1 ∧
    ¬ Displays (clusters inputA) 0 2 1 ∧
    ¬ Displays (clusters inputB) 0 2 1 ∧
    ¬ Displays (clusters inputC) 0 2 1 := by
  sorry

theorem rooted_exact_optimizer (t : Tree) (ht : Candidate t) :
    36 ≤ rootedScore (clusters t) ∧
      (rootedScore (clusters t) = 36 ↔ clusters t = target) := by
  sorry

theorem exact_weight_cone (a b c : ℝ) : IsMinimizer a b c ↔ InCone a b c := by
  sorry

theorem exact_unique_weight_cone (a b c : ℝ) :
    IsUniqueMinimizer a b c ↔ InsideCone a b c := by
  sorry

theorem target_distance_bound (t : Tree) (ht : Candidate t) :
    l1 (clusters t) target ≤ 42 := by
  sorry

end MSSParetoChallenge
