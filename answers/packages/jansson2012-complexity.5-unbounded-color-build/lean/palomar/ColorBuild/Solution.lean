module
public import ColorBuild.Main

@[expose] public section
open Finset
namespace ColorBuildChallenge
open ColorBuild

theorem separation (k p : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) :
    Fintype.card (Taxon k p) = 2 * k * (p + 1) ∧
    BuildCost (Instance k p) univ (1 + k * (p + 1)) ∧
    (∀ n, BuildCost (Instance k p) univ n → n = 1 + k * (p + 1)) ∧
    IsPhyloHierarchy univ (competitor k p) ∧
    Consistent (Instance k p) (competitor k p) ∧
    (competitor k p).card ≤ k + p + 2 := by
  exact ColorBuild.separation k p hk hp

theorem unbounded_ratio (r : ℕ) :
    ∃ k p : ℕ, 2 ≤ k ∧ 2 ≤ p ∧
      IsPhyloHierarchy univ (competitor k p) ∧
      Consistent (Instance k p) (competitor k p) ∧
      BuildCost (Instance k p) univ (1 + k * (p + 1)) ∧
      ∀ n, BuildCost (Instance k p) univ n → r * (competitor k p).card < n := by
  exact ColorBuild.unbounded_ratio r

end ColorBuildChallenge
