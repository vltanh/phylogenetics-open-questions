import OPR.ChallengeDefs.Defs

namespace OPR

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

end OPR
