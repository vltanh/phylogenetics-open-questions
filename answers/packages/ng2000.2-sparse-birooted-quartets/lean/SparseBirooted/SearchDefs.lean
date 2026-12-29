module

public import SparseBirooted.CoreDefs

@[expose] public section

namespace SparseBirooted

variable {α : Type}

abbrev HasPair (s : α → Prop) (q : Quartet α) : Prop :=
  (s q.a ∧ s q.b) ∨ (s q.c ∧ s q.d)

abbrev TrivialOn (s : α → Prop) (q : Quartet α) : Prop :=
  (¬ s q.a ∧ ¬ s q.b) ∨ (¬ s q.c ∧ ¬ s q.d) ∨ ¬ HasPair s q

def Partial (T : Tree α) (q : Quartet α) : Prop :=
  TrivialOn (fun v => T.Mem v) q ∨
    T.Clade q.a q.b q.c q.d ∨ T.Clade q.c q.d q.a q.b

variable [DecidableEq α]

def taxa : Tree α → Finset α
  | .leaf v => {v}
  | .fork l r => taxa l ∪ taxa r

abbrev CompatibleSplit (A B : Finset α) (q : Quartet α) : Prop :=
  TrivialOn (fun v => v ∈ A ∪ B) q ∨ HasPair (fun v => v ∈ A) q ∨ HasPair (fun v => v ∈ B) q

def Feasible (Q : List (Quartet α)) (S : Finset α) : Prop :=
  ∃ T : Tree α, T.Unique ∧ taxa T = S ∧ ∀ q ∈ Q, Partial T q

/-- The depth limit suffices once it reaches the number of available leaves. -/
def search (Q : List (Quartet α)) : Nat → Finset α → Bool
  | 0, _ => false
  | depth + 1, S =>
    decide (S.card = 1 ∨ ∃ A ∈ S.powerset, 0 < A.card ∧ 0 < (S \ A).card ∧
      (∀ q ∈ Q, CompatibleSplit A (S \ A) q) ∧
      search Q depth A = true ∧ search Q depth (S \ A) = true)

def solve (L : List α) (Q : List (Quartet α)) (x y : α) : Bool :=
  let S := (coreTaxa L Q x y).toFinset
  search (core Q x y) S.card S

end SparseBirooted
