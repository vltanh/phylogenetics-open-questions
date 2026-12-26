module
public import SparseQuest.Model

@[expose] public noncomputable section

namespace SparseQuest

variable {α : Type*} [DecidableEq α]

def screenPair (X : Finset (Split α)) (A B : Split α) (o : Query α) : Finset (Split α) :=
  X.filter fun C => (C ≠ A ∧ C ≠ B) ∨ restrictSplit C o.1 = some o.2

inductive PairTrace (anchor : α) (T : Finset (Split α)) :
    Finset (Split α) → List (Query α) → Finset (Split α) → Prop
  | done (X : Finset (Split α)) : PairTrace anchor T X [] X
  | next {X Y : Finset (Split α)} {A B : Split α} {qs : List (Query α)} {o : Query α}
      (left : A ∈ X) (right : B ∈ X) (cross : Conflict A B)
      (a : anchor ∈ o.1) (w : Witnesses o.1 A B) (good : Displays T o)
      (rest : PairTrace anchor T (screenPair X A B o) qs Y) :
        PairTrace anchor T X (o :: qs) Y

end SparseQuest
