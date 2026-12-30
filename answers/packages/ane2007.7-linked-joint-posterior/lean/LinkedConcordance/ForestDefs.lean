module

public import LinkedConcordance.StateDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace LinkedConcordance


variable {n m p : ℕ}

def fuse (D : Samples n → Finset (Samples n)) (A B : Finset (Samples n)) :
    Samples n → Finset (Samples n) :=
  fun i => if i ∈ A ∪ B then A ∪ B else D i

def note (h : Finset (Finset (Samples n))) (C : Finset (Samples n)) :
    Finset (Finset (Samples n)) :=
  if 2 ≤ C.card ∧ C.card < n then insert C h else h

inductive Forest (n : ℕ) :
    (Samples n → Finset (Samples n)) → Finset (Finset (Samples n)) → Prop
  | leaves : Forest n (fun i => {i}) ∅
  | join {D h} (tree : Forest n D h) {A B : Finset (Samples n)}
      (left : A.Nonempty) (right : B.Nonempty) (apart : Disjoint A B)
      (fromLeft : ∀ i ∈ A, D i = A) (fromRight : ∀ i ∈ B, D i = B) :
      Forest n (fuse D A B) (note h (A ∪ B))

def State.traces (s : State n m p) : Prop :=
  ∀ l, ∃ D, Forest n D (s.recorded l) ∧
    ∀ b ∈ s.chromosomes, ∀ i ∈ b.descendants l, D i = b.descendants l

def LocalTree (h : Finset (Finset (Samples n))) : Prop :=
  Forest n (fun _ => Finset.univ) h

end LinkedConcordance
