module
public import CanonicalConflicts.Model
public section

namespace CanonicalConflictsDraft
open Finset

variable {X : Type*} [DecidableEq X]

theorem canonical_kept_is_greatest (r : Finset (Arc X)) :
    CanonicalRealizes r (CanonicalKept r) ∧
      ∀ s, CanonicalRealizes r s → s ⊆ CanonicalKept r := by
  sorry

theorem proof_core_blocks_residual_subsets (r c : Finset (Arc X)) (e : Arc X)
    (hc : ProofCore r c e) :
    ∀ s, s ⊆ r → Admissible s → ¬ c ⊆ s := by
  sorry

theorem fixed_edge_core_exists (r : Finset (Arc X)) (e : Arc X) (he : e ∈ r)
    (hb : (e.1 ≠ e.2 ∧ e.2.val.card = 1) ∨
      (Plus r e.2 e.1 ∧ ¬ Reach r e.2 e.1)) :
    ∃ c, ProofCore r c e ∧ ∀ d, d ⊂ c → ¬ ProofCore r d e := by
  sorry

theorem conflict_branch_exact (r c : Finset (Arc X)) (e : Arc X)
    (hc : ProofCore r c e) (k : Nat) :
    (∃ s, s ⊆ r ∧ Admissible s ∧ r.card ≤ s.card + (k + 1)) ↔
      ∃ f ∈ c, ∃ s, s ⊆ r.erase f ∧ Admissible s ∧
        (r.erase f).card ≤ s.card + k := by
  sorry

end CanonicalConflictsDraft
