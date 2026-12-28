import OPR.ChallengeDefs.Main
import OPR.ChallengeDefs.Sparsity

namespace OPR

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
