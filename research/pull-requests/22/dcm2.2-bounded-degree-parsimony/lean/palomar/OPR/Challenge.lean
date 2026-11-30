import Init.Data.List.Perm
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Sum

/-! Independent statement of the reduction. The holes are intentional Palomar
challenge placeholders; no proof module imports this file. -/

-- BEGIN SHARED DEFINITIONS
namespace OPR

/-- A rooted binary tree, with information only at its leaves. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | fork : BTree α → BTree α → BTree α
  deriving DecidableEq, Repr

namespace BTree

def map (f : α → β) : BTree α → BTree β
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (map f l) (map f r)

def leaves : BTree α → List α
  | .leaf a => [a]
  | .fork l r => leaves l ++ leaves r

end BTree

/-- The three nonempty subsets of the binary character alphabet. -/
inductive State where
  | zero | one | both
  deriving DecidableEq, Repr

/-- Membership in a Fitch state set, encoded as a zero/one penalty. -/
def miss : State → Bool → Nat
  | .zero, false => 0
  | .one, true => 0
  | .both, _ => 0
  | _, _ => 1

/-- The Fitch intersection-or-union operation and its change increment. -/
def combine : State → State → Nat × State
  | .zero, .zero => (0, .zero)
  | .zero, .one => (1, .both)
  | .zero, .both => (0, .zero)
  | .one, .zero => (1, .both)
  | .one, .one => (0, .one)
  | .one, .both => (0, .one)
  | .both, .zero => (0, .zero)
  | .both, .one => (0, .one)
  | .both, .both => (0, .both)

/-- Fitch's score and final root state set. -/
def fitch : BTree Bool → Nat × State
  | .leaf b => (0, if b then .one else .zero)
  | .fork l r =>
    let x := fitch l
    let y := fitch r
    let z := combine x.2 y.2
    (x.1 + y.1 + z.1, z.2)

/-- The three local binary resolutions of a rooted trichotomy. -/
inductive Mode where
  | positive | negative | neutral
  deriving DecidableEq, Repr

/-- The two pendant subtrees are p,q; the third child continues the comb. -/
def resolve (m : Mode) (p q t : BTree α) : BTree α :=
  match m with
  | .positive => .fork p (.fork q t)
  | .negative => .fork q (.fork p t)
  | .neutral => .fork (.fork p q) t

/-- Taxon names are independent of the resolution and of the character. -/
inductive Taxon (α : Type) where
  | left | right
  | cherry : α → Bool → Bool → Taxon α
  deriving DecidableEq, Repr

def cherry (v : α) (side : Bool) : BTree (Taxon α) :=
  .fork (.leaf (.cherry v side false)) (.leaf (.cherry v side true))

/-- A caterpillar of trichotomies, resolved using a common assignment of modes. -/
def comb (vars : List α) (ρ : α → Mode) : BTree (Taxon α) :=
  match vars with
  | [] => .leaf .right
  | v :: vs => resolve (ρ v) (cherry v false) (cherry v true) (comb vs ρ)

def tree (vars : List α) (ρ : α → Mode) : BTree (Taxon α) :=
  .fork (.leaf .left) (comb vars ρ)

/-- `none` means the variable is absent; `some b` is the literal asking for b. -/
abbrev Clause (α : Type) := α → Option Bool

/-- Absent variables get mixed cherries; present literals get opposite homogeneous cherries. -/
def character (c : Clause α) : Taxon α → Bool
  | .left => false
  | .right => true
  | .cherry v side copy =>
    match c v with
    | none => copy
    | some polarity => if polarity then side else !side

def modeMatches : Mode → Bool → Bool
  | .positive, true => true
  | .negative, false => true
  | _, _ => false

def satisfies (vars : List α) (c : Clause α) (ρ : α → Mode) : Bool :=
  vars.any (fun v => match c v with
    | none => false
    | some p => modeMatches (ρ v) p)

/-- Per-site contribution forced independently of clause satisfaction. -/
def baseCost (vars : List α) (c : Clause α) : Nat :=
  (vars.map (fun v => if (c v).isSome then 1 else 2)).sum

def change (a b : Bool) : Nat := if a = b then 0 else 1

inductive Extension : BTree Bool → Type where
  | leaf (b : Bool) : Extension (.leaf b)
  | fork {l r : BTree Bool} (b : Bool) : Extension l → Extension r →
      Extension (.fork l r)

namespace Extension

def root : {t : BTree Bool} → Extension t → Bool
  | _, .leaf b => b
  | _, .fork b _ _ => b

def cost : {t : BTree Bool} → Extension t → Nat
  | _, .leaf _ => 0
  | _, .fork b l r => cost l + change b (root l) + cost r + change b (root r)

end Extension

namespace BTree

def bind (t : BTree α) (f : α → BTree β) : BTree β :=
  match t with
  | .leaf a => f a
  | .fork l r => .fork (bind l f) (bind r f)

inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

end BTree

inductive Port where
  | p | q | t
  deriving DecidableEq, Repr

def graft (shape : BTree Port) (p q t : BTree α) : BTree α :=
  shape.bind (fun x => match x with | .p => p | .q => q | .t => t)

def ValidShape (shape : BTree Port) : Prop :=
  shape.leaves.Perm [.p, .q, .t]

inductive Skeleton (α : Type) where
  | leaf : α → Skeleton α
  | fork : Skeleton α → Skeleton α → Skeleton α
  | triple : Skeleton α → Skeleton α → Skeleton α → Skeleton α
  deriving Repr

namespace Skeleton

inductive Refines : Skeleton α → BTree α → Prop where
  | leaf (a) : Refines (.leaf a) (.leaf a)
  | fork {l r l' r'} : Refines l l' → Refines r r' →
      Refines (.fork l r) (.fork l' r')
  | triple {p q t p' q' t'} (shape : BTree Port) :
      ValidShape shape → Refines p p' → Refines q q' → Refines t t' →
      Refines (.triple p q t) (graft shape p' q' t')
  | same {s t u} : Refines s t → BTree.Same t u → Refines s u

def leaves : Skeleton α → List α
  | .leaf a => [a]
  | .fork l r => l.leaves ++ r.leaves
  | .triple p q t => p.leaves ++ q.leaves ++ t.leaves

def degrees (parent : Bool) : Skeleton α → List Nat
  | .leaf _ => [if parent then 1 else 0]
  | .fork l r => (if parent then 3 else 2) :: (degrees true l ++ degrees true r)
  | .triple p q t => (if parent then 4 else 3) ::
      (degrees true p ++ degrees true q ++ degrees true t)

end Skeleton

def skeletonCherry (v : α) (side : Bool) : Skeleton (Taxon α) :=
  .fork (.leaf (.cherry v side false)) (.leaf (.cherry v side true))

def skeletonComb : List α → Skeleton (Taxon α)
  | [] => .leaf .right
  | v :: vs => .triple (skeletonCherry v false) (skeletonCherry v true) (skeletonComb vs)

def skeleton (vars : List α) : Skeleton (Taxon α) :=
  .fork (.leaf .left) (skeletonComb vars)

def unrootedDegrees (vars : List α) : List Nat :=
  1 :: (skeletonComb vars).degrees true

def clauseSize (vars : List α) (c : Clause α) : Nat :=
  (vars.filter (fun v => (c v).isSome)).length

def outputMatrix (vars : List α) (cs : List (Clause α)) : List (List Bool) :=
  cs.map (fun c => (skeleton vars).leaves.map (character c))

def booleanModes (a : α → Bool) : α → Mode :=
  fun v => if a v then .positive else .negative

def complete (ρ : α → Mode) : α → Bool :=
  fun v => match ρ v with
    | .positive => true
    | _ => false

def clauseTrue (vars : List α) (c : Clause α) (a : α → Bool) : Bool :=
  vars.any (fun v => match c v with
    | none => false
    | some p => a v == p)

def profileScore (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) : Nat :=
  (cs.map (fun c => (fitch (BTree.map (character c) (tree vars ρ))).1)).sum

def profileBase (vars : List α) (cs : List (Clause α)) : Nat :=
  (cs.map (baseCost vars)).sum

def unsatisfied (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) : Nat :=
  (cs.map (fun c => if satisfies vars c ρ then 0 else 1)).sum

def booleanUnsatisfied (vars : List α) (cs : List (Clause α)) (a : α → Bool) : Nat :=
  (cs.map (fun c => if clauseTrue vars c a then 0 else 1)).sum

def treeScore (cs : List (Clause α)) (t : BTree (Taxon α)) : Nat :=
  (cs.map (fun c => (fitch (t.map (character c))).1)).sum

inductive ProfileExtension : List (Clause α) → BTree (Taxon α) → Type where
  | nil {t} : ProfileExtension [] t
  | cons {c cs t} : Extension (t.map (character c)) → ProfileExtension cs t →
      ProfileExtension (c :: cs) t

namespace ProfileExtension

def cost : {cs : List (Clause α)} → {t : BTree (Taxon α)} → ProfileExtension cs t → Nat
  | _, _, .nil => 0
  | _, _, .cons e es => e.cost + cost es

end ProfileExtension

def OPRFeasible (vars : List α) (cs : List (Clause α)) (budget : Nat) : Prop :=
  ∃ t : BTree (Taxon α), Skeleton.Refines (skeleton vars) t ∧
    ∃ es : ProfileExtension cs t, es.cost ≤ budget

def background : Taxon α → Bool := character (fun _ => none)

def difference (c : Clause α) (a : Taxon α) : Bool :=
  character c a != background a

def characterDistance (vars : List α) (c : Clause α) : Nat :=
  ((skeleton vars).leaves.filter (difference c)).length

abbrev BinaryCharacter (α : Type) := Taxon α → Bool

def active (χ : BinaryCharacter α) (v : α) : Bool :=
  (χ (.cherry v false false) == χ (.cherry v false true)) &&
    (χ (.cherry v true false) == χ (.cherry v true true))

def activeVars (vars : List α) (χ : BinaryCharacter α) : List α :=
  vars.filter (active χ)

def siteDistance (vars : List α) (χ : BinaryCharacter α) : Nat :=
  ((skeleton vars).leaves.filter (fun a => χ a != background a)).length

def siteScore (vars : List α) (χ : BinaryCharacter α) (ρ : α → Mode) : Nat :=
  (fitch ((tree vars ρ).map χ)).1

def binaryProfileScore (cs : List (BinaryCharacter α)) (t : BTree (Taxon α)) : Nat :=
  (cs.map (fun χ => (fitch (t.map χ)).1)).sum

structure CharacterRow (α : Type) where
  owner : Option α
  costs : Mode → Nat

def modeTable (p n z : Nat) : Mode → Nat
  | .positive => p
  | .negative => n
  | .neutral => z

def compileCharacter (vars : List α) (χ : BinaryCharacter α) : CharacterRow α :=
  ⟨(activeVars vars χ).head?, modeTable
    (siteScore vars χ (fun _ => .positive))
    (siteScore vars χ (fun _ => .negative))
    (siteScore vars χ (fun _ => .neutral))⟩

def rowValue (r : CharacterRow α) (ρ : α → Mode) : Nat :=
  r.costs (match r.owner with | none => .neutral | some v => ρ v)

def compileProfile (vars : List α) (cs : List (BinaryCharacter α)) : List (CharacterRow α) :=
  cs.map (compileCharacter vars)

def rowScore (rows : List (CharacterRow α)) (ρ : α → Mode) : Nat :=
  (rows.map (fun r => rowValue r ρ)).sum

def constantCost (rows : List (CharacterRow α)) : Nat :=
  (rows.map (fun r => if r.owner.isNone then r.costs .neutral else 0)).sum

def bucketCost [DecidableEq α] (rows : List (CharacterRow α)) (v : α) (m : Mode) : Nat :=
  (rows.map (fun r => if r.owner = some v then r.costs m else 0)).sum

def bestMode (f : Mode → Nat) : Mode :=
  if f .positive ≤ f .negative then
    if f .positive ≤ f .neutral then .positive else .neutral
  else if f .negative ≤ f .neutral then .negative else .neutral

def optimizeRows [DecidableEq α] (rows : List (CharacterRow α)) : α → Mode :=
  fun v => bestMode (bucketCost rows v)

def optimizeProfile [DecidableEq α] (vars : List α) (cs : List (BinaryCharacter α)) :
    α → Mode :=
  optimizeRows (compileProfile vars cs)

inductive BinaryProfileExtension : List (BinaryCharacter α) → BTree (Taxon α) → Type where
  | nil {t} : BinaryProfileExtension [] t
  | cons {χ cs t} : Extension (t.map χ) → BinaryProfileExtension cs t →
      BinaryProfileExtension (χ :: cs) t

namespace BinaryProfileExtension

def cost : {cs : List (BinaryCharacter α)} → {t : BTree (Taxon α)} →
    BinaryProfileExtension cs t → Nat
  | _, _, .nil => 0
  | _, _, .cons e es => e.cost + cost es

end BinaryProfileExtension

def BinaryOPRFeasible (vars : List α) (cs : List (BinaryCharacter α)) (budget : Nat) : Prop :=
  ∃ t : BTree (Taxon α), Skeleton.Refines (skeleton vars) t ∧
    ∃ es : BinaryProfileExtension cs t, es.cost ≤ budget

end OPR
-- END SHARED DEFINITIONS

namespace OPRChallenge
open OPR

/-- The uniform score identity for arbitrary profiles and local choices. -/
theorem exact_score (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) :
    profileScore vars cs ρ = profileBase vars cs + unsatisfied vars cs ρ := by
  sorry

/-- Every complete binary refinement is covered by the constructed family. -/
theorem refinement_coverage [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    {t : BTree (Taxon α)} (h : Skeleton.Refines (skeleton vars) t) :
    ∃ ρ : α → Mode, BTree.Same t (tree vars ρ) := by
  sorry

/-- Full feasibility uses actual ancestral assignments on arbitrary refinements. -/
theorem full_reduction [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (Clause α)) (budget : Nat) :
    (∃ a : α → Bool, booleanUnsatisfied vars cs a ≤ budget) ↔
      OPRFeasible vars cs (profileBase vars cs + budget) := by
  sorry

/-- Fitch's total score is the exact minimum over all ancestral assignments. -/
theorem ancestral_semantics (cs : List (Clause α)) (t : BTree (Taxon α)) :
    (∃ es : ProfileExtension cs t, es.cost = treeScore cs t) ∧
      (∀ es : ProfileExtension cs t, treeScore cs t ≤ es.cost) := by
  sorry

/-- The reduction has linear-size topology, degree four, and polynomial-size data. -/
theorem input_certificate (vars : List α) (hn : vars.Nodup) (cs : List (Clause α)) :
    (skeleton vars).leaves.Nodup ∧
    (skeleton vars).leaves.length = 4 * vars.length + 2 ∧
    (∀ d ∈ unrootedDegrees vars, d ≤ 4) ∧
    (unrootedDegrees vars).length = 7 * vars.length + 2 ∧
    ((outputMatrix vars cs).map List.length).sum = cs.length * (4 * vars.length + 2) := by
  sorry

/-- Every character is balanced and differs sparsely from one fixed background. -/
theorem sparse_balanced_data (vars : List α) (c : Clause α) :
    (∀ bit : Bool, (((skeleton vars).leaves.map (character c)).count bit) =
      2 * vars.length + 1) ∧
    characterDistance vars c = 2 * clauseSize vars c := by
  sorry

theorem local_influence (vars : List α) (χ : BinaryCharacter α) :
    2 * (activeVars vars χ).length ≤ siteDistance vars χ ∧
      (∀ ρ σ : α → Mode,
        (∀ v ∈ vars, active χ v = true → ρ v = σ v) →
        siteScore vars χ ρ = siteScore vars χ σ) := by
  sorry


theorem unary_decomposition [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, (activeVars vars χ).length ≤ 1)
    (ρ : α → Mode) (budget : Nat) :
    binaryProfileScore cs (tree vars ρ) = constantCost (compileProfile vars cs) +
      (vars.map (fun v => bucketCost (compileProfile vars cs) v (ρ v))).sum ∧
    (BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget) := by
  sorry


theorem radius_three_algorithm [DecidableEq α] (vars : List α) (hn : vars.Nodup)
    (cs : List (BinaryCharacter α)) (h : ∀ χ ∈ cs, siteDistance vars χ ≤ 3)
    (budget : Nat) :
    BinaryOPRFeasible vars cs budget ↔
      binaryProfileScore cs (tree vars (optimizeProfile vars cs)) ≤ budget := by
  sorry

end OPRChallenge
