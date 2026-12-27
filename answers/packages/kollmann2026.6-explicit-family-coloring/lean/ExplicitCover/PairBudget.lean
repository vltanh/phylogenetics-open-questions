module

public import ExplicitCover.Table

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

open Pairs

/-- `lem:states` Each vector in the table consists of labels of that subtree. -/
theorem Proof.table_states (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hp : ∀ A ∈ F, A.card = 2) (m : Finset ℕ → Bool)
    (k : ℕ) (z v : Fin k → ℕ) (d : Pairs.table F m z T v) :
    ∀ i, v i ∈ T.leaves := by
  obtain ⟨R,_,rfl⟩ := (table_iff ht hp m z v).mp d
  exact fun i => last_in T (R i)

/-- `thm:states` The survivor-vector table decides mixed pair coverage. -/
theorem Proof.table (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (m : Finset ℕ → Bool) (k : ℕ) :
    Requests T F id m k ↔ ∃ z : Fin k → ℕ, (∀ i, z i ∈ T.leaves) ∧ Pairs.table F m z T z := by
  rw [mixed_iff ht hf k m]
  constructor
  · rintro ⟨R,c⟩
    have e := (table_iff ht hp m (out T R) (out T R)).mpr ⟨R,c,rfl⟩
    exact ⟨_,Proof.table_states _ ht _ hp _ _ _ _ e,e⟩
  rintro ⟨z,_,a⟩
  obtain ⟨R,d,rfl⟩ := (table_iff ht hp _ _ _).mp a
  exact ⟨R,d⟩

end ExplicitCover
