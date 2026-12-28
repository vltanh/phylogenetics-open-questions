import Init.Data.List.Perm
import Init.Data.List.Pairwise
import Init.Data.List.Nat.Sum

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

end OPR
