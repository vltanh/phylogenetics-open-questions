module
public import ArityThreshold.Results
@[expose] public section
namespace ArityThresholdChallenge
open ArityThreshold

/-- The two extensions of the common binet have exclusive labels 0 and 1 of
Fin 4, and shared labels 2 and 3. On Fin 3 the exclusive label is 0. -/
theorem two_trinet_classification (A B : Net 3)
    (ha : A.Binary ∧ A.LevelOne) (hb : B.Binary ∧ B.LevelOne)
    (e f : Fin 3 ↪ Fin 4) (he : (e : Fin 3 → Fin 4) = ![0,2,3])
    (hf : (f : Fin 3 → Fin 4) = ![1,2,3])
    (shared : Fin 2 ↪ Fin 3) (hs : (shared : Fin 2 → Fin 3) = ![1,2])
    (agrees : ∃ C : Net 2, C.Binary ∧ Subnet A shared C ∧ Subnet B shared C) :
    fits Net.AtMostTwo e f A B ∧ (fits Net.LevelOne e f A B ↔ ¬ exceptional A B) := by
  exact ArityThreshold.two_trinet_classification A B ha hb e f he hf shared hs agrees

/-- The transfer property fails at every arity above two on k+1 taxa. -/
theorem arity_threshold (k : ℕ) (hk : 3 ≤ k) :
    ∃ (e f : Fin k ↪ Fin (k+1)) (A B : Net k),
      Set.range e ≠ Set.range f ∧ A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      fits Net.AtMostTwo e f A B ∧ ¬ fits Net.LevelOne e f A B := by
  exact ArityThreshold.arity_threshold k hk

/-- Table in Theorem 1, counting leaf-labelled isomorphism classes. -/
theorem profile_counts (e f : Fin 3 ↪ Fin 4)
    (he : (e : Fin 3 → Fin 4) = ![0,2,3]) (hf : (f : Fin 3 → Fin 4) = ![1,2,3])
    (shared : Fin 2 ↪ Fin 3) (hs : (shared : Fin 2 → Fin 3) = ![1,2]) :
    let matched := fun A B : Net 3 => A.Binary ∧ A.LevelOne ∧ B.Binary ∧ B.LevelOne ∧
      ∃ C : Net 2, C.Binary ∧ Subnet A shared C ∧ Subnet B shared C
    ∃ (models : Fin 432 → Net 3 × Net 3),
      (∀ i, matched (models i).1 (models i).2) ∧
      (∀ A B, matched A B → ∃! i, Lift A (models i).1 (Equiv.refl _) ∧
                                    Lift B (models i).2 (Equiv.refl _)) ∧
      Nat.card {i : Fin 432 // fits (fun M => ∀ v, deg (M.edge · v) ≤ 1)
        e f (models i).1 (models i).2} = 9 ∧
      Nat.card {i : Fin 432 // fits Net.LevelOne e f (models i).1 (models i).2} = 426 := by
  exact ArityThreshold.profile_counts e f he hf shared hs

end ArityThresholdChallenge
