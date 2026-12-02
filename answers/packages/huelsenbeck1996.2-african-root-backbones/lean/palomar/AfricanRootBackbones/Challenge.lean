module

public import Mathlib

@[expose] public section

namespace AfricanRootBackbones

/-- An ordered presentation of a binary topology. The predicates below permit either orientation. -/
inductive Tree (α : Type) where
  | leaf (label : α)
  | fork (left right : Tree α)
  deriving DecidableEq

def Tree.leaves {α : Type} : Tree α → List α
  | .leaf a => [a]
  | .fork left right => left.leaves ++ right.leaves

def Tree.validOn {α : Type} [DecidableEq α] (X : Finset α) (t : Tree α) : Prop :=
  t.leaves.Nodup ∧ t.leaves.toFinset = X

def Tree.hits {α : Type} [DecidableEq α] (B : Finset α) (t : Tree α) : Bool :=
  t.leaves.any (fun a => decide (a ∈ B))

/-- Depth of the MRCA when the nonempty target set is contained in the tree. -/
def targetDepth {α : Type} [DecidableEq α] (B : Finset α) : Tree α → ℕ
  | .leaf _ => 0
  | .fork left right =>
      if left.hits B then
        if right.hits B then 0 else 1 + targetDepth B left
      else if right.hits B then 1 + targetDepth B right else 0

/-- Restriction with every single-child vertex suppressed, including the root. -/
def restrictTree {α : Type} [DecidableEq α] (keep : Finset α) : Tree α → Option (Tree α)
  | .leaf a => if a ∈ keep then some (.leaf a) else none
  | .fork left right =>
      match restrictTree keep left, restrictTree keep right with
      | some l, some r => some (.fork l r)
      | some l, none => some l
      | none, some r => some r
      | none, none => none

def displaysSpine {α : Type} [DecidableEq α] (B : Finset α) : List α → Tree α → Prop
  | [], t => t.leaves.toFinset = B
  | a :: rest, .fork left right =>
      (left = .leaf a ∧ displaysSpine B rest right) ∨
      (right = .leaf a ∧ displaysSpine B rest left)
  | _ :: _, .leaf _ => False

def displaysBackbone {α : Type} [DecidableEq α] (B : Finset α)
    (witnesses : List α) (t : Tree α) : Prop :=
  ∃ induced, restrictTree (B ∪ witnesses.toFinset) t = some induced ∧
    displaysSpine B witnesses induced

def witnessLists {α : Type} [DecidableEq α] : ℕ → Finset α → Finset (List α)
  | 0, _ => {[]}
  | d + 1, A => A.biUnion fun a => (witnessLists d (A.erase a)).image (List.cons a)

def hasClade {α : Type} [DecidableEq α] (cluster : Finset α) : Tree α → Prop
  | .leaf a => cluster = {a}
  | .fork left right =>
      cluster = (left.leaves ++ right.leaves).toFinset ∨
        hasClade cluster left ∨ hasClade cluster right

/-- An unrooted split written using its cluster opposite the designated outgroup. -/
def displaysOutgroupSplit {α : Type} [DecidableEq α] (o : α) (induced : Tree α)
    (away toward : Finset α) : Prop :=
  o ∉ induced.leaves ∧ hasClade away induced ∧
    toward = insert o (induced.leaves.toFinset \ away)

def displaysSpineSplits {α : Type} [DecidableEq α] (B : Finset α) (o : α)
    (witnesses : List α) (t : Tree α) : Prop :=
  ∃ induced, restrictTree (B ∪ witnesses.toFinset) t = some induced ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ witnesses.length →
      displaysOutgroupSplit o induced (B ∪ (witnesses.drop j).toFinset)
        (insert o (witnesses.take j).toFinset)

def hasTargetFreeChild {α : Type} [DecidableEq α] (B : Finset α) : Tree α → Prop
  | .leaf _ => False
  | .fork left right => left.hits B = false ∨ right.hits B = false

/-- Penny et al.'s two successive target-free side branches. -/
def pennyPattern {α : Type} [DecidableEq α] (B : Finset α) : Tree α → Prop
  | .leaf _ => False
  | .fork left right =>
      (left.hits B = false ∧ hasTargetFreeChild B right) ∨
      (right.hits B = false ∧ hasTargetFreeChild B left)

inductive FourTip where
  | a | b | x | y
  deriving DecidableEq, Fintype

def fourTarget : Finset FourTip := {.x, .y}

def cladeConstraint {α : Type} [DecidableEq α] (positive : Bool) (cluster : Finset α)
    (t : Tree α) : Prop :=
  if positive then hasClade cluster t else ¬ hasClade cluster t

/-- Vertex addresses descended left (false) or right (true). -/
def isLeafPath {α : Type} : Tree α → α → List Bool → Prop
  | .leaf a, b, [] => a = b
  | .fork left _, a, false :: path => isLeafPath left a path
  | .fork _ right, a, true :: path => isLeafPath right a path
  | _, _, _ => False

end AfricanRootBackbones

namespace AfricanRootBackbonesChallenge

open AfricanRootBackbones

theorem penny_pattern_iff_depth {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (hValid : t.validOn X)
    (hSize : 2 ≤ X.card) (hTarget : B.Nonempty) (hSubset : B ⊆ X) :
    pennyPattern B t ↔ 2 ≤ targetDepth B t := by
  sorry

theorem witness_lists_eq {α : Type} [DecidableEq α]
    (A : Finset α) (d : ℕ) (witnesses : List α) :
    witnesses ∈ witnessLists d A ↔
      witnesses.length = d ∧ witnesses.Nodup ∧ (∀ a ∈ witnesses, a ∈ A) := by
  sorry

theorem depth_iff_backbone {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (d : ℕ) (hValid : t.validOn X)
    (hSize : 2 ≤ X.card) (hTarget : B.Nonempty) (hSubset : B ⊆ X) :
    d ≤ targetDepth B t ↔
      ∃ witnesses ∈ witnessLists d (X \ B), displaysBackbone B witnesses t := by
  sorry

theorem backbone_iff_splits {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (o : α) (d : ℕ) (witnesses : List α)
    (hValid : t.validOn X) (hSize : 2 ≤ X.card) (hTarget : B.Nonempty)
    (hSubset : B ⊆ X) (hOutgroup : o ∉ X)
    (hWitnesses : witnesses ∈ witnessLists d (X \ B)) :
    displaysBackbone B witnesses t ↔ displaysSpineSplits B o witnesses t := by
  sorry

theorem witness_count {α : Type} [DecidableEq α] (A : Finset α) (d : ℕ) :
    (witnessLists d A).card = A.card.descFactorial d := by
  sorry

theorem no_single_clade (positive : Bool) (cluster : Finset FourTip) :
    ¬ ∀ t : Tree FourTip, t.validOn Finset.univ →
      (2 ≤ targetDepth fourTarget t ↔ cladeConstraint positive cluster t) := by
  sorry

theorem constrained_profile {α : Type} [DecidableEq α]
    (X B : Finset α) (space : Finset (Tree α)) (d : ℕ) (score : Tree α → ℝ)
    (hValid : ∀ t ∈ space, t.validOn X) (hSize : 2 ≤ X.card)
    (hTarget : B.Nonempty) (hSubset : B ⊆ X)
    (hFeasible : ∃ t ∈ space, d ≤ targetDepth B t) :
    sSup {r : ℝ | ∃ t ∈ space, d ≤ targetDepth B t ∧ score t = r} =
      sSup {m : ℝ | ∃ witnesses ∈ witnessLists d (X \ B),
        (∃ t ∈ space, displaysBackbone B witnesses t) ∧
        m = sSup {r : ℝ | ∃ t ∈ space, displaysBackbone B witnesses t ∧ score t = r}} := by
  sorry

theorem unconstrained_geography {α : Type} [DecidableEq α]
    (X B : Finset α) (t : Tree α) (hValid : t.validOn X) (hSize : 2 ≤ X.card) :
    ∃ state : List Bool → Bool,
      state [] = false ∧
      ∀ a path, isLeafPath t a path → state path = decide (a ∈ B) := by
  sorry

end AfricanRootBackbonesChallenge
