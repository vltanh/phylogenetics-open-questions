module

public import LevelTwoWern.Main
import Mathlib.Tactic

@[expose] public noncomputable section

namespace LevelTwoWern

/-- Sharp threshold for one-sided ambiguity on a common label set. `thm:sharp` -/
theorem ambiguity_threshold (n : ℕ) :
    (∃ N M : Network, N.leaves.card = n ∧ N.leaves = M.leaves ∧
      Valid N ∧ Valid M ∧ SimpleSuppression N ∧ SimpleSuppression M ∧
      ExactLevelTwo N ∧ ExactLevelTwo M ∧ GirthSix N ∧ GirthSix M ∧
      ¬ UnrootedIso N M ∧
      ∀ a b c d, Displays M a b c d → Displays N a b c d) ↔ 7 ≤ n := by
  constructor
  · rintro ⟨N,M,c,l,v,w,s,t,i,j,g,h,d,q⟩
    have lo := level_two_needs_six N v s i g
    by_contra! bad
    exact d (six_leaf_containment N M v w s t i j g h l (by omega) q)
  · intro bound
    let k := n - 7
    obtain ⟨c,l,v,w,i,j,g,h,d,_,_,q⟩ := grafted_collision k
    exact ⟨graft firstNet k,graft secondNet k,c.trans (Nat.add_sub_of_le bound),l,v,w,
      graft_simple _ (.inl rfl) k, graft_simple _ (.inr rfl) k,i,j,g,h,d,
      fun a b c d => (q a b c d).mpr⟩

end LevelTwoWern
