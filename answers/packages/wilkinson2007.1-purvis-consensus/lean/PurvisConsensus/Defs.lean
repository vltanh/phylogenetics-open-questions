import Mathlib

/-! Literal cluster-vertex parsimony. A retained fork is an internal edge;
`keep = false` contracts that edge. An outgroup R of state 0 is adjacent to
the ingroup root. Missing terminal states are minimized independently. -/
-- BEGIN SHARED DEFINITIONS
namespace PurvisConsensus

abbrev Taxon := Fin 6
abbrev Mask := Fin 64
abbrev Family := Finset Mask
abbrev Column := Mask × Mask

def union (A B : Mask) : Mask :=
  ⟨(A.val ||| B.val) % 64, Nat.mod_lt _ (by decide)⟩

def singleton (a : Taxon) : Mask :=
  ⟨2 ^ a.val % 64, Nat.mod_lt _ (by decide)⟩

def has (A : Mask) (a : Nat) : Bool := ((A.val >>> a) &&& 1) == 1

def disjoint (A B : Mask) : Bool := (A.val &&& B.val) == 0

def subsetMask (A B : Mask) : Bool := (A.val &&& B.val) == A.val

def Nontrivial (A : Mask) : Prop :=
  A ∉ ([0,1,2,4,8,16,32,63] : List Mask)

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

/-- On binary source trees, each proper nonsingleton child is coded 1,
its sister group is coded 0, and all other ingroup taxa are missing.
The common outgroup is always 0 and is accounted for in `assignmentCost`. -/
def encoding : Tree → List Column
  | .leaf _ => []
  | .fork _ l r => encoding l ++ encoding r ++
      (if Nontrivial (leaves l) then [(leaves l,leaves r)] else []) ++
      (if Nontrivial (leaves r) then [(leaves r,leaves l)] else [])

/-- Cluster vertices of the actual rooted topology, including its root. -/
def vertices (H : Family) : Family := insert 63 H

/-- For a hierarchy, strict supersets form a chain. The smallest numerical
bitmask is therefore exactly the nearest ancestor, not a chosen surrogate. -/
def parent (H : Family) (A : Mask) : Mask :=
  (((List.finRange 64).filter fun B =>
      decide (B ∈ vertices H ∧ A.val < B.val) && subsetMask A B).headD 63)

/-- Enumerate the present masks by scanning the fixed finite universe. -/
def elements (H : Family) : List Mask :=
  (List.finRange 64).filter (fun A => decide (A ∈ H))

/-- A subset of the internal vertices describes exactly those colored 1.
All omitted internal vertices are 0. -/
def assignmentCost (H : Family) (col : Column) (on : Family) : Nat :=
  (if (63 : Mask) ∈ on then 1 else 0) +
  ((elements H).map (fun A => if (A ∈ on ↔ parent H A ∈ on) then 0 else 1)).sum +
  ((List.finRange 6).map fun a =>
    if has col.1 a.val then
      if parent H (singleton a) ∈ on then 0 else 1
    else if has col.2 a.val then
      if parent H (singleton a) ∈ on then 1 else 0
    else 0).sum

/-- Enumerate the subsets of internal vertices in a deterministic order. -/
def colorings (H : Family) : List Family :=
  (elements (vertices H)).sublists.map List.toFinset

/-- Exact reversible binary parsimony: minimize over every internal coloring.
The seed is the feasible all-zero coloring, not an artificial lower bound. -/
def parsimony (H : Family) (col : Column) : Nat :=
  (((colorings H).map fun on => assignmentCost H col on).foldr
    Nat.min (assignmentCost H col ∅))

def inputA : Tree :=
  .fork true (.fork true (.leaf 0)
    (.fork true (.fork true (.leaf 1) (.leaf 3)) (.leaf 5)))
    (.fork true (.leaf 2) (.leaf 4))

def inputB : Tree :=
  .fork true (.fork true (.fork true (.fork true (.leaf 0)
    (.fork true (.leaf 1) (.leaf 4))) (.leaf 3)) (.leaf 2)) (.leaf 5)

def inputC : Tree :=
  .fork true (.fork true (.fork true (.fork true (.leaf 0) (.leaf 1))
    (.leaf 5)) (.leaf 3)) (.fork true (.leaf 2) (.leaf 4))

def witness : Tree :=
  .fork true (.fork true (.fork true (.leaf 0)
    (.fork true (.leaf 1) (.fork true (.leaf 2) (.leaf 4)))) (.leaf 3)) (.leaf 5)

def rival : Tree :=
  .fork true (.fork true (.fork true (.leaf 0)
    (.fork true (.leaf 1) (.fork true (.leaf 2) (.leaf 4)))) (.leaf 5)) (.leaf 3)

def extraRival : Tree :=
  .fork true (.leaf 2) (.fork true (.leaf 3)
    (.fork true (.fork true (.leaf 0) (.fork true (.leaf 1) (.leaf 4))) (.leaf 5)))

def target : Family := {20,22,23,31}

def costA (H : Family) : Nat := ((encoding inputA).map (parsimony H)).sum
def costB (H : Family) : Nat := ((encoding inputB).map (parsimony H)).sum
def costC (H : Family) : Nat := ((encoding inputC).map (parsimony H)).sum

def score (H : Family) : Nat := costA H + costB H + costC H

noncomputable def weightedScore (a b c : ℝ) (H : Family) : ℝ :=
  a * costA H + b * costB H + c * costC H

def Displays (H : Family) (a b c : Taxon) : Prop :=
  ∃ A ∈ H, has A a.val = true ∧ has A b.val = true ∧ has A c.val = false
instance (H : Family) (a b c : Taxon) : Decidable (Displays H a b c) :=
  inferInstanceAs (Decidable (∃ A ∈ H, _ ∧ _ ∧ _))

/-- A strict nesting Y below Y union Z, in exactly the source-paper sense. -/
def Nests (H : Family) (Y Z : Mask) : Prop :=
  ∃ A ∈ H, subsetMask Y A = true ∧ subsetMask Z A = false
instance (H : Family) (Y Z : Mask) : Decidable (Nests H Y Z) :=
  inferInstanceAs (Decidable (∃ A ∈ H, _ ∧ _))

def CommonOptimalClade (A : Mask) : Prop :=
  ∀ t : Tree, Candidate t → score (clusters t) = 17 → A ∈ clusters t

def StarDisplays (a b c : Taxon) : Prop :=
  ∃ A : Mask, CommonOptimalClade A ∧
    has A a.val = true ∧ has A b.val = true ∧ has A c.val = false

def f₀ (a b c : ℝ) : ℝ := -2*a + 3*b
def f₁ (a b c : ℝ) : ℝ := 3*b - 2*c
def f₂ (a b c : ℝ) : ℝ := a + b - c
def f₃ (a b c : ℝ) : ℝ := 2*a - b + 2*c

def InCone (a b c : ℝ) : Prop :=
  0 ≤ f₀ a b c ∧ 0 ≤ f₁ a b c ∧ 0 ≤ f₂ a b c ∧ 0 ≤ f₃ a b c

def InsideCone (a b c : ℝ) : Prop :=
  0 < f₀ a b c ∧ 0 < f₁ a b c ∧ 0 < f₂ a b c ∧ 0 < f₃ a b c

def IsMinimizer (a b c : ℝ) : Prop :=
  ∀ t : Tree, Candidate t → weightedScore a b c target ≤ weightedScore a b c (clusters t)

def IsUniqueMinimizer (a b c : ℝ) : Prop :=
  ∀ t : Tree, Candidate t → clusters t ≠ target →
    weightedScore a b c target < weightedScore a b c (clusters t)

end PurvisConsensus
-- END SHARED DEFINITIONS

namespace PurvisConsensus

/-- A balanced index over the generated hierarchy table. Only its leaves are entries. -/
inductive FamilyIndex where
  | empty
  | leaf (family : Family)
  | branch (left right : FamilyIndex)

def FamilyIndex.entries : FamilyIndex → List Family
  | .empty => []
  | .leaf H => [H]
  | .branch l r => l.entries ++ r.entries

/-- The low bits give the branch path; the last bit is the sentinel bit 1. -/
def FamilyIndex.find : FamilyIndex → Nat → Option Family
  | .empty, _ => none
  | .leaf H, code => if code = 1 then some H else none
  | .branch l r, code => if code % 2 = 0 then l.find (code / 2) else r.find (code / 2)

theorem FamilyIndex.find_mem {T : FamilyIndex} {code : Nat} {H : Family}
    (h : T.find code = some H) : H ∈ T.entries := by
  induction T generalizing code with
  | empty => simp [find] at h
  | leaf K =>
    unfold find at h
    split at h <;> simp_all [entries]
  | branch l r ihl ihr =>
    unfold find at h
    rw [entries, List.mem_append]
    split at h
    · exact Or.inl (ihl h)
    · exact Or.inr (ihr h)

structure ConeCert where
  denom : Nat
  k₀ : Nat
  k₁ : Nat
  k₂ : Nat
  k₃ : Nat
  e₀ : Nat
  e₁ : Nat
  e₂ : Nat
  deriving DecidableEq, Repr

def GoodCert (H : Family) (q : ConeCert) : Prop :=
  0 < q.denom ∧
  (q.denom : ℤ) * ((costA H : ℤ) - 6) =
    -2*q.k₀ + q.k₂ + 2*q.k₃ + q.e₀ ∧
  (q.denom : ℤ) * ((costB H : ℤ) - 5) =
    3*q.k₀ + 3*q.k₁ + q.k₂ - q.k₃ + q.e₁ ∧
  (q.denom : ℤ) * ((costC H : ℤ) - 6) =
    -2*q.k₁ - q.k₂ + 2*q.k₃ + q.e₂ ∧
  (H ≠ target → 0 < q.k₀ + q.k₁ + q.k₂ + q.k₃ + q.e₀)

instance (H : Family) (q : ConeCert) : Decidable (GoodCert H q) := by
  unfold GoodCert
  infer_instance

end PurvisConsensus
