module

public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Sum

@[expose] public section

namespace OPR

variable {α β : Type}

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

/-- The two pendant subtrees are p and q. The third child continues the comb. -/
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

/-- `none` means the variable is absent. `some b` is the literal asking for b. -/
abbrev Clause (α : Type) := α → Option Bool

/-- Absent variables get mixed cherries and present literals get opposite homogeneous cherries. -/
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

/-- The unit cost of a change across one edge. -/
def change (a b : Bool) : Nat := if a = b then 0 else 1

/-- All ancestral-state assignments extending the observed leaf states. -/
inductive Extension : BTree Bool → Type where
  | leaf (b : Bool) : Extension (.leaf b)
  | fork {l r : BTree Bool} (b : Bool) : Extension l → Extension r →
      Extension (.fork l r)

namespace Extension

/-- The state of the root vertex (including the observed state of a leaf). -/
def root : {t : BTree Bool} → Extension t → Bool
  | _, .leaf b => b
  | _, .fork b _ _ => b

/-- The number of edges with distinct endpoint states. -/
def cost : {t : BTree Bool} → Extension t → Nat
  | _, .leaf _ => 0
  | _, .fork b l r => cost l + change b (root l) + cost r + change b (root r)

end Extension

namespace BTree

def bind (t : BTree α) (f : α → BTree β) : BTree β :=
  match t with
  | .leaf a => f a
  | .fork l r => .fork (bind l f) (bind r f)

/-- Equality of unordered, leaf-labelled rooted binary trees. -/
inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

end BTree

/-- The three incident child subtrees at a polytomy. -/
inductive Port where
  | p | q | t
  deriving DecidableEq, Repr

def graft (shape : BTree Port) (p q t : BTree α) : BTree α :=
  shape.bind (fun x => match x with | .p => p | .q => q | .t => t)

/-- The local shape is any binary tree using each child port exactly once. -/
def ValidShape (shape : BTree Port) : Prop :=
  shape.leaves.Perm [.p, .q, .t]

/-- A partially resolved rooted tree. Arity three means unrooted degree four. -/
inductive Skeleton (α : Type) where
  | leaf : α → Skeleton α
  | fork : Skeleton α → Skeleton α → Skeleton α
  | triple : Skeleton α → Skeleton α → Skeleton α → Skeleton α
  deriving Repr

namespace Skeleton

/-- Complete binary refinement by arbitrary binary expansions at the
polytomies, with child order immaterial. -/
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

/-- Vertex degrees in the underlying rooted tree, including the parent edge
when `parent=true`. -/
def degrees (parent : Bool) : Skeleton α → List Nat
  | .leaf _ => [if parent then 1 else 0]
  | .fork l r => (if parent then 3 else 2) :: (degrees true l ++ degrees true r)
  | .triple p q t => (if parent then 4 else 3) ::
      (degrees true p ++ degrees true q ++ degrees true t)

end Skeleton

/-- The unresolved input has two fixed cherries at every degree-four vertex. -/
def skeletonCherry (v : α) (side : Bool) : Skeleton (Taxon α) :=
  .fork (.leaf (.cherry v side false)) (.leaf (.cherry v side true))

def skeletonComb : List α → Skeleton (Taxon α)
  | [] => .leaf .right
  | v :: vs => .triple (skeletonCherry v false) (skeletonCherry v true) (skeletonComb vs)

def skeleton (vars : List α) : Skeleton (Taxon α) :=
  .fork (.leaf .left) (skeletonComb vars)

/-- Degrees after suppressing the artificial binary root between the left
endpoint and the comb. Its removal changes neither remaining vertex degree. -/
def unrootedDegrees (vars : List α) : List Nat :=
  1 :: (skeletonComb vars).degrees true

/-- The number of distinct variables listed in a clause. -/
def clauseSize (vars : List α) (c : Clause α) : Nat :=
  (vars.filter (fun v => (c v).isSome)).length

/-- The output matrix has one binary character row per clause. -/
def outputMatrix (vars : List α) (cs : List (Clause α)) : List (List Bool) :=
  cs.map (fun c => (skeleton vars).leaves.map (character c))

/-- A Boolean assignment is embedded without using the neutral resolution. -/
def booleanModes (a : α → Bool) : α → Mode :=
  fun v => if a v then .positive else .negative

/-- A genuine truth assignment completes every neutral resolution as false. -/
def complete (ρ : α → Mode) : α → Bool :=
  fun v => match ρ v with
    | .positive => true
    | _ => false

def clauseTrue (vars : List α) (c : Clause α) (a : α → Bool) : Bool :=
  vars.any (fun v => match c v with
    | none => false
    | some p => a v == p)

/-- Clause multisets, including repeated characters, are allowed. -/
def profileScore (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) : Nat :=
  (cs.map (fun c => (fitch (BTree.map (character c) (tree vars ρ))).1)).sum

def profileBase (vars : List α) (cs : List (Clause α)) : Nat :=
  (cs.map (baseCost vars)).sum

def unsatisfied (vars : List α) (cs : List (Clause α)) (ρ : α → Mode) : Nat :=
  (cs.map (fun c => if satisfies vars c ρ then 0 else 1)).sum

/-- The number of clauses falsified by an ordinary Boolean assignment. -/
def booleanUnsatisfied (vars : List α) (cs : List (Clause α)) (a : α → Bool) : Nat :=
  (cs.map (fun c => if clauseTrue vars c a then 0 else 1)).sum

/-- Parsimony of the binary characters on an arbitrary candidate tree. -/
def treeScore (cs : List (Clause α)) (t : BTree (Taxon α)) : Nat :=
  (cs.map (fun c => (fitch (t.map (character c))).1)).sum

/-- Independent ancestral assignments for every character of the profile. -/
inductive ProfileExtension : List (Clause α) → BTree (Taxon α) → Type where
  | nil {t} : ProfileExtension [] t
  | cons {c cs t} : Extension (t.map (character c)) → ProfileExtension cs t →
      ProfileExtension (c :: cs) t

namespace ProfileExtension

def cost : {cs : List (Clause α)} → {t : BTree (Taxon α)} → ProfileExtension cs t → Nat
  | _, _, .nil => 0
  | _, _, .cons e es => e.cost + cost es

end ProfileExtension

/-- Feasibility stated only with refinements and explicit ancestral assignments. -/
def OPRFeasible (vars : List α) (cs : List (Clause α)) (budget : Nat) : Prop :=
  ∃ t : BTree (Taxon α), Skeleton.Refines (skeleton vars) t ∧
    ∃ es : ProfileExtension cs t, es.cost ≤ budget

/-- The common reference character uses mixed cherries at every variable. -/
def background : Taxon α → Bool := character (fun _ => none)

def difference (c : Clause α) (a : Taxon α) : Bool :=
  character c a != background a

def characterDistance (vars : List α) (c : Clause α) : Nat :=
  ((skeleton vars).leaves.filter (difference c)).length

/-- A Boolean state for each taxon. -/
abbrev BinaryCharacter (α : Type) := Taxon α → Bool

/-- Both pendant cherries are homogeneous. Only such a vertex can matter. -/
def active (χ : BinaryCharacter α) (v : α) : Bool :=
  (χ (.cherry v false false) == χ (.cherry v false true)) &&
    (χ (.cherry v true false) == χ (.cherry v true true))

def activeVars (vars : List α) (χ : BinaryCharacter α) : List α :=
  vars.filter (active χ)

/-- Hamming distance for an arbitrary character from the fixed mixed background. -/
def siteDistance (vars : List α) (χ : BinaryCharacter α) : Nat :=
  ((skeleton vars).leaves.filter (fun a => χ a != background a)).length

def siteScore (vars : List α) (χ : BinaryCharacter α) (ρ : α → Mode) : Nat :=
  (fitch ((tree vars ρ).map χ)).1

def binaryProfileScore (cs : List (BinaryCharacter α)) (t : BTree (Taxon α)) : Nat :=
  (cs.map (fun χ => (fitch (t.map χ)).1)).sum

/-- A constant or unary contribution, compiled from a character by three Fitch runs. -/
structure CharacterRow (α : Type) where
  owner : Option α
  costs : Mode → Nat

/-- Store three evaluated costs for constant-time selection. -/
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

/-- Deterministic minimum of the three local costs, with a fixed tie-breaking rule. -/
def bestMode (f : Mode → Nat) : Mode :=
  if f .positive ≤ f .negative then
    if f .positive ≤ f .neutral then .positive else .neutral
  else if f .negative ≤ f .neutral then .negative else .neutral

def optimizeRows [DecidableEq α] (rows : List (CharacterRow α)) : α → Mode :=
  fun v => bestMode (bucketCost rows v)

def optimizeProfile [DecidableEq α] (vars : List α) (cs : List (BinaryCharacter α)) :
    α → Mode :=
  optimizeRows (compileProfile vars cs)

/-- Independent explicit ancestral states for arbitrary binary characters. -/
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

/-- The arbitrary-character problem, using actual refinements and changed-edge costs. -/
def BinaryOPRFeasible (vars : List α) (cs : List (BinaryCharacter α)) (budget : Nat) : Prop :=
  ∃ t : BTree (Taxon α), Skeleton.Refines (skeleton vars) t ∧
    ∃ es : BinaryProfileExtension cs t, es.cost ≤ budget

end OPR
