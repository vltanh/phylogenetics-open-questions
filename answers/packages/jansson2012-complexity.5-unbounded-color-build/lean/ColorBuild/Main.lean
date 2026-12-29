module
public import ColorBuild.Proofs
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
namespace ColorBuild

/-- The complete two-parameter separation, including an execution and a feasible tree. -/
theorem separation (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    Fintype.card (Taxon k p) = 2 * k * (p + 1) ∧
    BuildCost (Instance k p) univ (1 + k * (p + 1)) ∧
    (∀ n, BuildCost (Instance k p) univ n → n = 1 + k * (p + 1)) ∧
    IsPhyloHierarchy univ (competitor k p) ∧
    Consistent (Instance k p) (competitor k p) ∧
    (competitor k p).card ≤ k + p + 2 := by
  exact ⟨taxon_card, execution_exists hk hp, fun _ => every_execution_cost hk hp,
    competitor_is_tree hk hp, competitor_consistent, competitor_card_le⟩

/-- No constant approximation guarantee holds, regardless of how optimal-color ties are broken.
The witness for integer factor r has k=p=2r+2 and is explicitly defined above. -/
theorem unbounded_ratio (r : ℕ) :
    ∃ k p : ℕ, 2 ≤ k ∧ 2 ≤ p ∧
      IsPhyloHierarchy univ (competitor k p) ∧
      Consistent (Instance k p) (competitor k p) ∧
      BuildCost (Instance k p) univ (1 + k * (p + 1)) ∧
      ∀ n, BuildCost (Instance k p) univ n → r * (competitor k p).card < n := by
  let t := 2 * r + 2
  have ht : 2 ≤ t := by omega
  refine ⟨t, t, ht, ht, competitor_is_tree ht ht, competitor_consistent,
    execution_exists ht ht, ?_⟩
  intro n hn
  rw [every_execution_cost ht ht hn]
  have hbound := Nat.mul_le_mul_left r (competitor_card_le (k := t) (p := t))
  have he : 1 + t * (t + 1) = r * (t + t + 2) + (4 * r + 7) := by
    dsimp [t]
    ring
  omega

end ColorBuild
