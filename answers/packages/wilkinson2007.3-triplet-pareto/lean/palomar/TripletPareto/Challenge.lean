module

public import Std
public import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TripletPareto

abbrev Taxon := Fin 6
abbrev Triple := Taxon × Taxon × Taxon
abbrev Mask := Fin 64

def union (A B : Mask) : Mask := ⟨(A.val ||| B.val) % 64, Nat.mod_lt _ (by decide)⟩
def singleton (a : Taxon) : Mask := ⟨2 ^ a.val % 64, Nat.mod_lt _ (by decide)⟩
def has (A : Mask) (a : Taxon) : Bool := ((A.val >>> a.val) &&& 1) == 1
def disjoint (A B : Mask) : Bool := (A.val &&& B.val) == 0

/-- Rooted binary trees. Empty branches are allowed and carry no relationships. -/
inductive Tree where
  | empty : Tree
  | leaf : Taxon → Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

@[simp] def leaves : Tree → Mask
  | .empty => 0
  | .leaf a => singleton a
  | .fork l r => union (leaves l) (leaves r)

/-- No taxon appears more than once. -/
@[simp] def Valid : Tree → Prop
  | .empty => True
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ disjoint (leaves l) (leaves r) = true

def validDecidable : (t : Tree) → Decidable (Valid t)
  | .empty => isTrue True.intro
  | .leaf _ => isTrue True.intro
  | .fork l r => by
    letI := validDecidable l
    letI := validDecidable r
    exact inferInstanceAs (Decidable (Valid l ∧ Valid r ∧ disjoint (leaves l) (leaves r) = true))

instance (t : Tree) : Decidable (Valid t) := validDecidable t

/-- The root displays ab|c when a,b are on one side and c on the other. -/
def Cross (q : Triple) (A B : Mask) : Prop :=
  (has A q.1 = true ∧ has A q.2.1 = true ∧ has B q.2.2 = true) ∨
  (has B q.1 = true ∧ has B q.2.1 = true ∧ has A q.2.2 = true)

instance (q : Triple) (A B : Mask) : Decidable (Cross q A B) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)))

/-- The number of nodes displaying a triple at their root split. -/
def hits : Tree → Triple → Nat
  | .empty, _ => 0
  | .leaf _, _ => 0
  | .fork l r, q => hits l q + hits r q + if Cross q (leaves l) (leaves r) then 1 else 0

/-- A rooted triple is displayed if some root split separates its pair from its outgroup. -/
def Displays (t : Tree) (q : Triple) : Prop := 0 < hits t q
instance (t : Tree) (q : Triple) : Decidable (Displays t q) :=
  inferInstanceAs (Decidable (0 < hits t q))

def inputA : Tree := (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 5)) (.leaf 4)) (.fork (.leaf 1) (.leaf 3))) (.leaf 2))
def inputB : Tree := (.fork (.fork (.fork (.fork (.leaf 0) (.leaf 5)) (.leaf 1)) (.fork (.leaf 2) (.leaf 4))) (.leaf 3))
def inputC : Tree := (.fork (.fork (.leaf 0) (.fork (.leaf 1) (.leaf 3))) (.fork (.fork (.leaf 2) (.leaf 4)) (.leaf 5)))
def witness : Tree := (.fork (.fork (.fork (.leaf 0) (.leaf 5)) (.fork (.leaf 2) (.leaf 4))) (.fork (.leaf 1) (.leaf 3)))

def profile : List Tree := [inputA, inputB, inputC]

def validTriples : List Triple :=
  ((List.finRange 6).flatMap fun a => (List.finRange 6).flatMap fun b =>
    (List.finRange 6).map fun c => (a, b, c)).filter
      (fun q => decide (q.1 < q.2.1 ∧ q.2.2 ≠ q.1 ∧ q.2.2 ≠ q.2.1))

def support (q : Triple) : Nat :=
  (profile.map fun t => if Displays t q then 1 else 0).sum

def weights : List (Triple × Nat) :=
  [((0, 1, 2), 3),
   ((0, 1, 3), 1),
   ((0, 1, 4), 2),
   ((0, 1, 5), 1),
   ((0, 2, 3), 1),
   ((0, 3, 2), 2),
   ((0, 3, 4), 1),
   ((0, 3, 5), 1),
   ((0, 4, 1), 1),
   ((0, 4, 2), 1),
   ((0, 4, 3), 2),
   ((0, 5, 1), 2),
   ((0, 5, 2), 2),
   ((0, 5, 3), 2),
   ((0, 5, 4), 2),
   ((1, 2, 3), 1),
   ((1, 3, 0), 2),
   ((1, 3, 2), 2),
   ((1, 3, 4), 2),
   ((1, 3, 5), 2),
   ((1, 4, 2), 1),
   ((1, 4, 3), 1),
   ((1, 5, 2), 2),
   ((1, 5, 3), 1),
   ((1, 5, 4), 1),
   ((2, 4, 0), 2),
   ((2, 4, 1), 2),
   ((2, 4, 3), 2),
   ((2, 4, 5), 2),
   ((2, 5, 0), 1),
   ((2, 5, 1), 1),
   ((2, 5, 3), 2),
   ((3, 4, 2), 1),
   ((3, 5, 2), 1),
   ((4, 5, 0), 1),
   ((4, 5, 1), 2),
   ((4, 5, 2), 1),
   ((4, 5, 3), 3)]

def fitScore (t : Tree) : Nat :=
  (validTriples.map fun q => support q * if Displays t q then 1 else 0).sum

def score (t : Tree) : Nat :=
  (weights.map fun qw => qw.2 * if Displays t qw.1 then 1 else 0).sum

def crossScore (A B : Mask) : Nat :=
  (weights.map fun qw => qw.2 * if Cross qw.1 A B then 1 else 0).sum

def rawScore : Tree → Nat
  | .empty => 0
  | .leaf _ => 0
  | .fork l r => rawScore l + rawScore r + crossScore (leaves l) (leaves r)

/-- An explicit certificate indexed by the leaf-set bitmask. -/
def bounds : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 2, 2, 9, 0, 0, 0, 2, 0, 2, 2, 9, 0, 2, 2, 7, 2, 7, 8, 20, 0, 0, 0, 2, 0, 2, 2, 9, 0, 2, 2, 8, 2, 7, 7, 20, 0, 2, 2, 7, 2, 8, 7, 20, 3, 9, 9, 20, 9, 20, 20, 36]

def upper (S : Mask) : Nat := bounds[S.val]?.getD 0

end TripletPareto

@[expose] public section
namespace TripletParetoChallenge
open TripletPareto

theorem fitScore_le_rawScore (t : Tree) : fitScore t ≤ rawScore t := by
  sorry

theorem split_certificate : ∀ A B : Mask, disjoint A B = true →
    upper A + upper B + crossScore A B ≤ upper (union A B) := by
  sorry

theorem rawScore_le_upper (t : Tree) (ht : Valid t) : rawScore t ≤ upper (leaves t) := by
  sorry

theorem fitScore_le_36 (t : Tree) (ht : Valid t) (hfull : leaves t = 63) :
    fitScore t ≤ 36 := by
  sorry

theorem witness_score : fitScore witness = 36 := by
  sorry

theorem input_scores : ∀ t ∈ profile, fitScore t = 36 := by
  sorry

theorem input_triple_counts :
    (profile.map fun t => (validTriples.filter fun q => decide (Displays t q)).length) =
      [20, 20, 20] := by
  sorry

theorem pareto_counterexample :
    (∀ t ∈ profile, Valid t ∧ leaves t = 63) ∧
    Valid witness ∧ leaves witness = 63 ∧
    (∀ t, Valid t → leaves t = 63 → fitScore t ≤ fitScore witness) ∧
    (∀ t ∈ profile, Displays t (0, 1, 2)) ∧
    (∀ t ∈ profile, ¬ Displays t (0, 2, 1)) ∧
    ¬ Displays witness (0, 1, 2) ∧ Displays witness (0, 2, 1) := by
  sorry

end TripletParetoChallenge
