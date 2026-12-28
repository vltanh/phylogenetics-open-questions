module

public import ExplicitCover.FromMatch

set_option autoImplicit false

@[expose] public section

namespace ExplicitCover
open ExplicitCover.Tree Finset

open Pairs

/-- `thm:pairs` The loss jobs of a listed family of pairs have distinct eligible slots
exactly at feasible budgets. -/
theorem Proof.pair_matching (T : Tree) (ht : T.labels.Nodup)
    (F : Finset (Finset ℕ)) (hf : ∀ A ∈ F, Target T A) (hp : ∀ A ∈ F, A.card = 2)
    (k : ℕ) : Coverable T F k ↔ Pairs.Slots T F k := by
  rw [rows_iff ht hf]
  constructor
  · rintro ⟨R,m⟩
    obtain ⟨e,h,_⟩ := match_rows ht hp R m
    exact ⟨h.ranks,e,h.inj,h.valid⟩
  rintro ⟨u,e,i,w⟩
  obtain ⟨R,m,_⟩ := realize ht hp (e := e) ⟨u,i,w⟩
  exact ⟨R,m⟩

end ExplicitCover
