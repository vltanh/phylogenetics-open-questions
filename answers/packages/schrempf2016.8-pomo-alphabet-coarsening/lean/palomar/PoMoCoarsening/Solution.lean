import PoMoCoarsening.Example

namespace PoMoCoarseningChallenge
open PoMoCoarsening

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]

theorem lumpable_iff (q : A → A → ℝ) (f : A → B) (N : ℕ)
    (drift : (B → ℕ) → (Observation B → ℝ) → ℝ) (hN : 2 ≤ N) :
    Lumpable q f N drift ↔ MutationLumpable q f ∧ InternalClosed q f := by
  exact PoMoCoarsening.lumpable_iff q f N drift hN

theorem open_blocks_iff (q : A → A → ℝ) (f : A → B) (N : ℕ)
    (drift : (B → ℕ) → (Observation B → ℝ) → ℝ) (hN : 2 ≤ N)
    (ho : OpenBlocks q f) :
    Lumpable q f N drift ↔ MutationLumpable q f ∧ NoInternal q f := by
  exact PoMoCoarsening.open_blocks_iff q f N drift hN ho

theorem example_mutation_lumpable (ε : ℝ) : MutationLumpable (exampleQ ε) exampleMap := by
  exact PoMoCoarsening.example_mutation_lumpable ε

theorem example_pomo_not_lumpable (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N)
    (drift : (Bool → ℕ) → (Observation Bool → ℝ) → ℝ) :
    ¬Lumpable (exampleQ ε) exampleMap N drift := by
  exact PoMoCoarsening.example_pomo_not_lumpable ε hε N hN drift

end PoMoCoarseningChallenge
