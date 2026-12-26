import ExpectedSubtrees.ChallengeDefs.Reduction

set_option autoImplicit false

namespace ExpectedSubtrees
section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Record (n : Nat) (K : Type) := TargetTree n × K

def sepRecords (n : Nat) : List (Record n K) :=
  (List.finRange (3*n+1)).flatMap fun i =>
    ((List.finRange (3*n+1)).filter fun j => decide (i ≠ j)).flatMap fun j =>
      (List.finRange 3).flatMap fun p =>
        ((List.finRange 3).filter fun q => decide (p ≠ q)).flatMap fun q =>
          (List.finRange 3).map fun r => (sepTree i j p q r, 1)

def singleRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).map fun c => (trueTree (variableIndex v c),beta a)

def gateRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).map fun c => (pairTree (gateIndex n) (variableIndex v c),a)

def vertexRecords (n : Nat) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun v =>
    (List.finRange 3).flatMap fun c =>
      ((List.finRange 3).filter fun d => decide (c ≠ d)).map fun d =>
        (pairTree (variableIndex v c) (variableIndex v d),a)

def edgeRecords {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : List (Record n K) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (E u v)).flatMap fun v =>
      (List.finRange 3).map fun c => (pairTree (variableIndex u c) (variableIndex v c),a)

def inputList {n : Nat} (E : Fin n → Fin n → Prop) (a : K) : List (Record n K) :=
  sepRecords n ++ [(anchorTree n,1),(trueTree (gateIndex n),a)] ++ singleRecords n a ++
    gateRecords n a ++ vertexRecords n a ++ edgeRecords E a

def ListFeasible {n : Nat} (qs : List (Record n K)) : Prop :=
  ∃ xs : Atoms K (TargetTree n), Probability xs ∧
    (∀ z ∈ xs, ValidTree z.2) ∧
    ∀ r ∈ qs, mass xs (fun T => T.Displays r.1) = r.2

end
end
end ExpectedSubtrees
