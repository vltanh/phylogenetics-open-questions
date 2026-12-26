module

public import Mathlib

@[expose] public section

/-!
Finite semantics for the NJMerge reachability note.  A matrix has a zero
diagonal when `HollowSymmetric` holds.  `Forces` compares the distinguished
unordered pair with every other unordered pair.  The `Schedule` bijections
record changes of the active labels.
-/
-- BEGIN SHARED DEFINITIONS
namespace ReachableNJ

open scoped BigOperators

abbrev Matrix (α : Type*) := α → α → ℚ

def HollowSymmetric {α : Type*} (D : Matrix α) : Prop :=
  (∀ i, D i i = 0) ∧ ∀ i j, D i j = D j i

def Bounded {α : Type*} (D : Matrix α) (B : ℚ) : Prop :=
  ∀ i j, -B ≤ D i j ∧ D i j ≤ B

def row {α : Type*} [Fintype α] (D : Matrix α) (i : α) : ℚ := ∑ j, D i j

def qScore {α : Type*} [Fintype α] (D : Matrix α) (i j : α) : ℚ :=
  ((Fintype.card α : ℚ) - 2) * D i j - row D i - row D j

def pull {α β : Type*} (e : α ≃ β) (D : Matrix β) : Matrix α :=
  fun i j => D (e i) (e j)

def pendant {α : Type*} [DecidableEq α] (D : Matrix α) (a : α → ℚ) : Matrix α :=
  fun i j => D i j + a i + a j - if i = j then 2 * a i else 0

def expand {α : Type*} (E : Matrix (Option α)) (M : ℚ) : Matrix (Sum Bool α)
  | .inl b, .inl c => if b = c then 0 else -M
  | .inl _, .inr i => E none (some i)
  | .inr i, .inl _ => E (some i) none
  | .inr i, .inr j => E (some i) (some j)

def reduce {α : Type*} (D : Matrix (Sum Bool α)) : Matrix (Option α)
  | none, none => 0
  | none, some i => (D (.inl false) (.inr i) + D (.inl true) (.inr i)
      - D (.inl false) (.inl true)) / 2
  | some i, none => (D (.inr i) (.inl false) + D (.inr i) (.inl true)
      - D (.inl false) (.inl true)) / 2
  | some i, some j => D (.inr i) (.inr j)

def Forces {α : Type*} [Fintype α] (D : Matrix (Sum Bool α)) : Prop :=
  (∀ i, qScore D (.inl false) (.inl true) < qScore D (.inl false) (.inr i)) ∧
  (∀ i, qScore D (.inl false) (.inl true) < qScore D (.inl true) (.inr i)) ∧
  ∀ i j, i ≠ j → qScore D (.inl false) (.inl true) < qScore D (.inr i) (.inr j)

def StrictMetric {α : Type*} (D : Matrix α) : Prop :=
  HollowSymmetric D ∧ (∀ i j, i ≠ j → 0 < D i j) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → D i j < D i k + D k j

inductive Schedule : ℕ → Type
  | done (n : ℕ) : Schedule n
  | join {k : ℕ} (hk : 3 ≤ k)
      (e : Fin (k + 2) ≃ Sum Bool (Fin k))
      (f : Option (Fin k) ≃ Fin (k + 1))
      (tail : Schedule (k + 1)) : Schedule (k + 2)

def steps : {n : ℕ} → Schedule n → ℕ
  | _, .done _ => 0
  | _, .join _ _ _ tail => steps tail + 1

def amplitude : {n : ℕ} → Schedule n → ℕ
  | _, .done _ => 1
  | _, .join (k := k) _ _ _ tail => 8 * (k + 2) * amplitude tail

def Realizes : {n : ℕ} → Schedule n → Matrix (Fin n) → Prop
  | _, .done _, _ => True
  | _, .join _ e f tail, D =>
      Forces (pull e.symm D) ∧ Realizes tail (pull f.symm (reduce (pull e.symm D)))


abbrev Quartet (α : Type*) := Fin 4 → α

namespace Quartet
variable {α β : Type*}
def Good (q : Quartet α) : Prop := Function.Injective q
def map (f : α → β) (q : Quartet α) : Quartet β := f ∘ q
def taxa [DecidableEq α] (q : Quartet α) : Finset α := Finset.univ.image q
def side [DecidableEq α] (q : Quartet α) (b : Bool) : Finset α :=
  if b then {q 2, q 3} else {q 0, q 1}
def SideSeparated [DecidableEq α] (q r : Quartet α) : Prop :=
  ∃ b c : Bool, Disjoint (side q b) (side r c)

end Quartet
inductive Tree (α : Type*)
  | leaf (label : α)
  | node (left right : Tree α)

namespace Tree
variable {α β : Type*}
def map (f : α → β) : Tree α → Tree β
  | leaf x => leaf (f x)
  | node l r => node (map f l) (map f r)
def leaves [DecidableEq α] : Tree α → Finset α
  | leaf x => {x}
  | node l r => leaves l ∪ leaves r
def WellFormed [DecidableEq α] : Tree α → Prop
  | leaf _ => True
  | node l r => WellFormed l ∧ WellFormed r ∧ Disjoint (leaves l) (leaves r)
def Separates [DecidableEq α] (S : Finset α) (q : Quartet α) : Prop :=
  (q 0 ∈ S ∧ q 1 ∈ S ∧ q 2 ∉ S ∧ q 3 ∉ S) ∨
  (q 2 ∈ S ∧ q 3 ∈ S ∧ q 0 ∉ S ∧ q 1 ∉ S)
def Displays [DecidableEq α] : Tree α → Quartet α → Prop
  | leaf x, q => Separates {x} q
  | node l r, q => Separates (leaves (node l r)) q ∨ Displays l q ∨ Displays r q
def extend (xs : List α) (t : Tree α) : Tree α :=
  xs.foldr (fun x u => node (leaf x) u) t
def cherry (q : Quartet α) (b : Bool) : Tree α :=
  if b then node (leaf (q 2)) (leaf (q 3)) else node (leaf (q 0)) (leaf (q 1))

end Tree
def profileTaxa {ι α : Type*} [Fintype ι] [DecidableEq α] (Q : ι → Quartet α) : Finset α :=
  (Finset.univ : Finset (ι × Fin 4)).image (fun p => Q p.1 p.2)
def Compatible {ι α : Type*} [Fintype ι] [DecidableEq α] (Q : ι → Quartet α) : Prop :=
  ∃ t : Tree α, t.WellFormed ∧ t.leaves = profileTaxa Q ∧ ∀ i, t.Displays (Q i)
def liftTaxon {α : Type*} (x : α) : α × Option ℕ := (x, none)

section OccurrenceDefinitions
variable {α : Type*} [DecidableEq α]
def FirstOccurrence (taxon : ℕ → α) (i : ℕ) : Prop :=
  ∀ j, j < i → taxon j ≠ taxon i
noncomputable def occurrenceLabel (taxon : ℕ → α) (s i : ℕ) : α × Option ℕ := by
  classical
  exact (taxon i, if i < s ∨ FirstOccurrence taxon i then none else some i)
def occurrence {m : ℕ} (i : Fin m) (j : Fin 4) : ℕ := 4 * i.val + j.val
def sourceProfile {m : ℕ} (taxon : ℕ → α) (i : Fin m) : Quartet α :=
  fun j => taxon (occurrence i j)
noncomputable def currentProfile {m : ℕ} (taxon : ℕ → α) (s : ℕ)
    (i : Fin m) : Quartet (α × Option ℕ) := fun j => occurrenceLabel taxon s (occurrence i j)
def absorb (x : α) (p : ℕ) (l : α × Option ℕ) : α × Option ℕ :=
  if l = (x, some p) then (x, none) else l

end OccurrenceDefinitions

section Subproblems
variable {α ι : Type*} [DecidableEq α]

/-- A quartet is required inside a subtree containing at least three of its labels. -/
def Required (S : Finset α) (q : Quartet α) : Prop :=
  (q 0 ∈ S ∧ q 1 ∈ S ∧ (q 2 ∈ S ∨ q 3 ∈ S)) ∨
  (q 2 ∈ S ∧ q 3 ∈ S ∧ (q 0 ∈ S ∨ q 1 ∈ S))

def Feasible (Q : ι → Quartet α) (S : Finset α) : Prop :=
  ∃ t : Tree α, t.WellFormed ∧ t.leaves = S ∧ ∀ i, Required S (Q i) → t.Displays (Q i)

def SplitOK (Q : ι → Quartet α) (A B : Finset α) : Prop :=
  ∀ i, Required (A ∪ B) (Q i) →
    Required A (Q i) ∨ Required B (Q i) ∨ Tree.Separates A (Q i) ∨ Tree.Separates B (Q i)

def identify (x y z : α) := if z = y then x else z

def Allowed (Q : ι → Quartet α) (S : Finset α) (x y : α) : Prop :=
  ∃ t : Tree α, t.WellFormed ∧ t.leaves = S.erase y ∧
    ∀ i, t.Displays (Quartet.map (identify x y) (Q i))

/-- The two sides of a row must remain disjoint after a contraction. -/
def Apart (q : Quartet α) : Prop :=
  q 0 ≠ q 2 ∧ q 0 ≠ q 3 ∧ q 1 ≠ q 2 ∧ q 1 ≠ q 3

/-- Keep exactly the rows whose mapped labels are still distinct. -/
def surviving (Q : ι → Quartet α) (x y : α) :
    {i // Quartet.Good (Quartet.map (identify x y) (Q i))} → Quartet α :=
  fun i => Quartet.map (identify x y) (Q i.1)

def Tree.graft (x y : α) : Tree α → Tree α
  | .leaf z => if z = x then .node (.leaf x) (.leaf y) else .leaf z
  | .node l r => .node (Tree.graft x y l) (Tree.graft x y r)

def Tree.Siblings (x y : α) : Tree α → Prop
  | .leaf _ => False
  | .node l r => (l = .leaf x ∧ r = .leaf y) ∨ (l = .leaf y ∧ r = .leaf x) ∨
      Tree.Siblings x y l ∨ Tree.Siblings x y r

/-- Joins retain the first label. Reversing them restores the recorded cherries. -/
def rebuild (z : α) : List (α × α) → Tree α
  | [] => .leaf z
  | (x,y) :: rest => Tree.graft x y (rebuild z rest)

def PairedWith (q : Quartet α) (x y : α) : Prop :=
  (q 0 = x ∧ q 1 = y) ∨ (q 1 = x ∧ q 0 = y) ∨
  (q 2 = x ∧ q 3 = y) ∨ (q 3 = x ∧ q 2 = y)

def withoutLabel (Q : ι → Quartet α) (y : α) :
    {i // y ∉ Quartet.taxa (Q i)} → Quartet α :=
  fun i => Q i.1

end Subproblems

universe u v

/-- A history can stop only when no distinct active labels pass the test. -/
inductive ExactRun {α : Type u} [DecidableEq α] :
    {ι : Type v} → (ι → Quartet α) → Finset α → List (α × α) → α → Prop
  | stop {ι : Type v} {Q : ι → Quartet α} {S : Finset α} {z : α}
      (active : z ∈ S)
      (blocked : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ Allowed Q S x y) :
      ExactRun Q S [] z
  | join {ι : Type v} {Q : ι → Quartet α} {S : Finset α} {x y z : α}
      {rest : List (α × α)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
      (permit : Allowed Q S x y)
      (tail : ExactRun (surviving Q x y) (S.erase y) rest z) :
      ExactRun Q S ((x,y) :: rest) z

def obstruction : Fin 3 → Quartet (Fin 5) :=
  ![![0,1,2,3], ![0,1,2,4], ![0,3,1,4]]

end ReachableNJ
-- END SHARED DEFINITIONS
