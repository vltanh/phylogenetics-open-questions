module

public import LevelOneCover.General
public import LevelOneCover.Guide

set_option autoImplicit false

@[expose] public section

namespace LevelOneCover
open Finset Relation

open Network

noncomputable section

open scoped Classical

variable {N M B H T U P Q : Network} {x y z u v w a b r : ℕ}
variable {A : Finset Arc} {Y Z K : Finset ℕ} {p : Pair} {e : Arc} {S I O : List Pair}

/-- `lem:binary` -/
theorem binary_conventions (N : Network) (b : Bool) (h : N.Binary) :
    N.Phylo ∧ (∀ p, advance b N p = N.pick p) ∧
      (FiniteOrchardCover b N ↔ FiniteCover N) := by
  exact ⟨h.phylo,h.advance b,h.phylo.shows_cover.trans h.cover⟩

/-- `lem:binary` -/
theorem binary_cover_test (N : Network) (h : N.Binary) :
    (N.localTest = true ↔ FiniteCover N) ∧
      (N.Generated ↔ FiniteCover N) := by
  exact ⟨localTest_iff h,generated_iff.trans (and_iff_right h)⟩

/-- `lem:binary` -/
theorem simultaneous_test (N T : Network) (h : N.Binary) (t : T.Binary)
    (d : T.leaves ⊆ N.leaves) :
    (pairTest N.arcs.card N T = true ↔ CommonMinimal N T) ∧
      (CommonMinimal N T ↔ CommonSurvives N T) := by
  exact ⟨test_iff h t le_rfl,survives_iff h t d⟩

/-- `lem:binary` -/
theorem binary_small (N T : Network) (S : List Pair) (h : N.Binary)
    (a : MinimalReduction N S) (t : T.Tree) (d : T.leaves ⊆ N.leaves)
    (m : T.leaves.card ≤ 2) : CommonSurvives N T := by
  exact guide_small h a t d m

/-- `thm:bridge` -/
theorem binary_substitution (B H : Network) (x k : ℕ)
    (l : B.Link x H) (h : B.Binary) (g : H.Binary) :
    (FiniteCover (B.fill x H) ↔ FiniteCover B ∧ FiniteCover H) ∧
      (BoundedCover (B.fill x H) k ↔ BoundedCover B k ∧ BoundedCover H k) := by
  refine ⟨finite_parts l h g,?_⟩
  cases k with
  | zero =>
    have z (N : Network) : BoundedCover N 0 := by
      intro T d k
      exact ((Nat.not_le.mpr (card_pos.mpr d.1.1.clean.leaves)) k).elim
    exact iff_of_true (z _) ⟨z _,z _⟩
  | succ k => exact bounded_parts l h g (by omega)

end
end LevelOneCover
