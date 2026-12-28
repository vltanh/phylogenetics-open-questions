import ExpectedSubtrees.ChallengeDefs.Trees
import ExpectedSubtrees.ChallengeDefs.Coloring

set_option autoImplicit false

namespace ExpectedSubtrees
section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev TargetTree (n : Nat) := BTree (Label (3*n+1))

def gateIndex (n : Nat) : Fin (3*n+1) := ⟨0,by omega⟩

def variableIndex {n : Nat} (v : Fin n) (c : Fin 3) : Fin (3*n+1) :=
  ⟨3*v.val+c.val+1,by omega⟩

def sepTree {m : Nat} (i j : Fin m) (p q r : Fin 3) : BTree (Label m) :=
  .fork (.fork (.leaf (lab i p)) (.leaf (lab i q))) (.leaf (lab j r))

def anchorTree (n : Nat) : TargetTree n :=
  .fork (.fork (.leaf (lab (gateIndex n) 0)) (.leaf (lab (gateIndex n) 1))) (.leaf none)

inductive Query {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : TargetTree n → K → Prop where
  | separation (i j : Fin (3*n+1)) (hij : i ≠ j) (p q r : Fin 3) (hpq : p ≠ q) :
      Query E a (sepTree i j p q r) 1
  | anchor : Query E a (anchorTree n) 1
  | gate : Query E a (trueTree (gateIndex n)) a
  | single (v : Fin n) (c : Fin 3) : Query E a (trueTree (variableIndex v c)) (beta a)
  | gatePair (v : Fin n) (c : Fin 3) :
      Query E a (pairTree (gateIndex n) (variableIndex v c)) a
  | vertexPair (v : Fin n) (c d : Fin 3) (hcd : c ≠ d) :
      Query E a (pairTree (variableIndex v c) (variableIndex v d)) a
  | edgePair (u v : Fin n) (huv : E u v) (c : Fin 3) :
      Query E a (pairTree (variableIndex u c) (variableIndex v c)) a

def ValidTree {n : Nat} (T : TargetTree n) : Prop :=
  T.Unique ∧ ∀ x : Label (3*n+1), T.Mem x

def IsLift {n : Nat} (E : Fin n → Fin n → Prop) (a : K)
    (xs : Atoms K (TargetTree n)) : Prop :=
  Probability xs ∧
  (∀ z ∈ xs, ValidTree z.2) ∧
  ∀ q p, Query E a q p → mass xs (fun T => T.Displays q) = p

def ExpectedFeasible {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : Prop :=
  ∃ xs : Atoms K (TargetTree n), IsLift E a xs

def witnessBits {n : Nat} (color : Fin n → Fin 3) (r : Fin 4)
    (i : Fin (3*n+1)) : Bool :=
  if hi : i.val = 0 then decide (gateState r)
  else
    let v : Fin n := ⟨(i.val-1)/3,by have hn := i.isLt; omega⟩
    let c : Fin 3 := ⟨(i.val-1)%3,Nat.mod_lt _ (by decide)⟩
    decide (witnessState color r v c)

def witnessTree {n : Nat} (color : Fin n → Fin 3) (r : Fin 4) : TargetTree n :=
  canonical (witnessBits color r)

def witnessLaw {n : Nat} (a : K) (color : Fin n → Fin 3) : Atoms K (TargetTree n) :=
  mapAtoms (witnessTree color) (fourAtoms a)

end
end
end ExpectedSubtrees
