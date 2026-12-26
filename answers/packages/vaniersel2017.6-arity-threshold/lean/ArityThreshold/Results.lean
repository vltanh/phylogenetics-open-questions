module
public import ArityThreshold.Retic
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section
namespace ArityThreshold.GraphGoals

def two_trinet_classification : Prop := ∀ (A B : Net 3)
    (_ : A.Binary ∧ A.LevelOne) (_ : B.Binary ∧ B.LevelOne)
    (e f : Fin 3 ↪ Fin 4) (_ : (e : Fin 3 → Fin 4) = ![0,2,3])
    (_ : (f : Fin 3 → Fin 4) = ![1,2,3])
    (shared : Fin 2 ↪ Fin 3) (_ : (shared : Fin 2 → Fin 3) = ![1,2])
    (_ : ∃ C : Net 2, C.Binary ∧ Subnet A shared C ∧ Subnet B shared C),
    fits Net.AtMostTwo e f A B ∧ (fits Net.LevelOne e f A B ↔ ¬ exceptional A B)

def arity_threshold : Prop := ∀ (k : ℕ) (_ : 3 ≤ k),
    ∃ (e f : Fin k ↪ Fin (k+1)) (A B : Net k),
      Set.range e ≠ Set.range f ∧ A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      fits Net.AtMostTwo e f A B ∧ ¬ fits Net.LevelOne e f A B

def profile_counts : Prop := ∀ (e f : Fin 3 ↪ Fin 4)
    (_ : (e : Fin 3 → Fin 4) = ![0,2,3]) (_ : (f : Fin 3 → Fin 4) = ![1,2,3])
    (shared : Fin 2 ↪ Fin 3) (_ : (shared : Fin 2 → Fin 3) = ![1,2]),
    let matched := fun A B : Net 3 => A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      ∃ C : Net 2, C.Binary ∧ Subnet A shared C ∧ Subnet B shared C
    ∃ (models : Fin 432 → Net 3 × Net 3),
      (∀ i, matched (models i).1 (models i).2) ∧
      (∀ A B, matched A B → ∃! i, Lift A (models i).1 (Equiv.refl _) ∧
                                    Lift B (models i).2 (Equiv.refl _)) ∧
      Nat.card {i : Fin 432 // fits (fun M => ∀ v, deg (M.edge · v) ≤ 1)
        e f (models i).1 (models i).2} = 9 ∧
      Nat.card {i : Fin 432 // fits Net.LevelOne e f (models i).1 (models i).2} = 426

end ArityThreshold.GraphGoals
