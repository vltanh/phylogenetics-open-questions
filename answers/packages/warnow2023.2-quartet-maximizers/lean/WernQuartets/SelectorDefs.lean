module
public import WernQuartets.Rules
import Mathlib.Tactic
@[expose] public noncomputable section
namespace WernQuartets
open Finset Filter
open scoped Classical

def conflict {n : ℕ} (Q : Profile n) (a b c d : Fin n) : Prop :=
  let f := resolve Q
  (f a b c d ∧ f a c b d) ∨ (f a b c d ∧ f a d b c) ∨ (f a c b d ∧ f a d b c)

def parallelPairs {α : Type} (a b c d x y z w : α) : Prop :=
  let pair := fun i j u v : α => (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  (pair a b x y ∧ pair c d z w) ∨ (pair c d x y ∧ pair a b z w)

def panel {n : ℕ} (Q : Profile n) (x y i j k l : Fin n) : Prop :=
  conflict Q x y i j ∧ conflict Q x i j k ∧ conflict Q y i j k ∧
    conflict Q x i j l ∧ conflict Q y i j l ∧ conflict Q x i k l ∧
    ¬conflict Q i j k l

def selectProfile {n : ℕ} (Q : Profile n) : Profile n :=
  {q | q ∈ Q ∧ (¬conflict Q (q 0) (q 1) (q 2) (q 3) ∨
    ∃ x y i j k l : Fin n, panel Q x y i j k l ∧
      (parallelPairs (q 0) (q 1) (q 2) (q 3) x i y j ∨
       (parallelPairs (q 0) (q 1) (q 2) (q 3) x i j k ∧
        resolve Q x i y j ∧ resolve Q x i y k)))}

end WernQuartets
