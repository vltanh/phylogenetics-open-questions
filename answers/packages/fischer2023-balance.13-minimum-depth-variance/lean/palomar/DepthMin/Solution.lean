module
public import DepthMin.Main
public noncomputable section
namespace DepthMinChallenge
open DepthMin Filter Topology
open scoped BigOperators

theorem profileCriterion (m n : ℕ) (hn : 2^m<n ∧ n<2^(m+1)) (t : Shape) (ht : t ∈ domain true n) : t ∈ minimizers true n ↔ ∃ a ∈ active m n, t.depths=profile n a := by
  apply DepthMin.profileCriterion <;> assumption

theorem explicitMinimum (m n : ℕ) (hn : 2^m<n ∧ n<2^(m+1)) : (active m n).Nonempty ∧ (∀ t ∈ minimizers true n, variance t.depths=value m n) := by
  apply DepthMin.explicitMinimum <;> assumption

theorem binaryPower (m : ℕ) : (minimizers true (2^m)).card=1 ∧ ∀ t ∈ minimizers true (2^m), num t.depths=0 := by
  apply DepthMin.binaryPower <;> assumption

theorem countRecursion (p : List ℕ) (hp : 2≤p.length) : countProfile p=pairSum p := by
  apply DepthMin.countRecursion <;> assumption

theorem binaryCount (m n : ℕ) (hn : 2^m<n ∧ n<2^(m+1)) : (minimizers true n).card=∑ t ∈ active m n, countProfile (profile n t) := by
  apply DepthMin.binaryCount <;> assumption

theorem arbitraryCount (n : ℕ) (hn : 1≤n) : (minimizers false n).card=∑ h ∈ Finset.range (Nat.log2 n+1), equalLevel h n := by
  apply DepthMin.arbitraryCount <;> assumption

theorem firstNonbalancedExample : (minimizers true 184).card=26463 ∧ ∀ t ∈ minimizers true 184, num t.depths=8055 := by
  apply DepthMin.firstNonbalancedExample <;> assumption

theorem fixedDeficit (r : ℕ) (hr : 1≤r) : ∃ P : Polynomial ℚ, ∃ h₀ : ℕ, ∀ h : ℕ, h₀≤h → ((minimizers true (2^h-r)).card : ℚ)=P.eval (h : ℚ) := by
  apply DepthMin.fixedDeficit <;> assumption
end DepthMinChallenge
