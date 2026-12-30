module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
@[expose] public section
-- BEGIN SHARED DEFINITIONS
namespace EwensEntropy

/-- The positive ordered sample counts of k classes among n observations. -/
def counts : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n=0 then {[]} else ∅
  | k+1, n => (Finset.range n).biUnion fun j =>
      (counts k (n-(j+1))).image (List.cons (j+1))

/-- The common normalization in Ewens's conditional equation (30) cancels. -/
def weight (xs : List ℕ) : ℚ := ((xs.map fun (j : ℕ) => (j:ℚ)⁻¹).prod)

def key (xs : List ℕ) : ℕ := (xs.map fun (j : ℕ) => j^j).prod

noncomputable def entropy (n : ℕ) (xs : List ℕ) : ℝ :=
  - (xs.map fun (j : ℕ) => ((j:ℝ)/n) * Real.log ((j:ℝ)/n)).sum

def total (k n : ℕ) : ℚ := ∑ xs ∈ counts k n, weight xs

noncomputable def probability (k n : ℕ) (e : List ℕ → Prop) : ℚ := by
  classical
  exact (∑ xs ∈ (counts k n).filter e, weight xs) / total k n

/-- Denominator with the positive ordered part chosen at each step. -/
def normalizer : ℕ → ℕ → ℚ
  | 0, n => if n=0 then 1 else 0
  | k+1, n => ∑ j ∈ Finset.range n, ((j+1:ℕ):ℚ)⁻¹ * normalizer k (n-(j+1))

/-- Weight at a single product, with an exact divisibility test. -/
def atom : ℕ → ℕ → ℕ → ℚ
  | 0, n, h => if n=0 ∧ h=1 then 1 else 0
  | k+1, n, h => ∑ j ∈ Finset.range n,
      if (j+1)^(j+1) ∣ h then ((j+1:ℕ):ℚ)⁻¹ * atom k (n-(j+1)) (h/(j+1)^(j+1)) else 0

/-- Weight at products at most h. -/
def cumulative : ℕ → ℕ → ℕ → ℚ
  | 0, n, h => if n=0 ∧ 1≤h then 1 else 0
  | k+1, n, h => ∑ j ∈ Finset.range n,
      ((j+1:ℕ):ℚ)⁻¹ * cumulative k (n-(j+1)) (h/(j+1)^(j+1))

end EwensEntropy
-- END SHARED DEFINITIONS

namespace EwensEntropyChallenge
open EwensEntropy

/-- Result 1. -/
theorem entropy_key {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    entropy n xs = Real.log n - Real.log (key xs)/n := by
  sorry

/-- Result 1. -/
theorem key_tail {k n : ℕ} {xs ys : List ℕ} (hn : 0<n)
    (hx : xs ∈ counts k n) (hy : ys ∈ counts k n) :
    entropy n ys ≤ entropy n xs ↔ key xs ≤ key ys := by
  sorry

/-- Result 2. -/
theorem exact_normalizer (k n : ℕ) : normalizer k n = total k n := by
  sorry

/-- Result 2. -/
theorem total_pos {k n : ℕ} (hk : 0<k) (hle : k≤n) : 0 < total k n := by
  sorry

/-- Result 3. -/
theorem exact_mass {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n ys = entropy n xs) = atom k n (key xs)/normalizer k n := by
  sorry

/-- Result 3. -/
theorem upper_tail {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n xs ≤ entropy n ys) = cumulative k n (key xs)/normalizer k n := by
  sorry

/-- Result 3. -/
theorem lower_tail {k n : ℕ} {xs : List ℕ} (hn : 0<n) (hx : xs ∈ counts k n) :
    probability k n (fun ys => entropy n ys ≤ entropy n xs) =
      (normalizer k n-cumulative k n (key xs-1))/normalizer k n := by
  sorry

/-- Result 4. -/
theorem tail_valid (k n : ℕ) (hk : 0<k) (hkn : k≤n) (score : List ℕ → ℝ)
    (level : ℚ) (hlevel : 0≤level) :
    probability k n (fun xs => probability k n (fun ys => score ys ≤ score xs) ≤ level) ≤ level := by
  sorry

/-- Result 5. -/
theorem collision :
    key [2,2,2,2,2,6] = 47775744 ∧ key [1,1,3,3,4,4] = 47775744 ∧
    entropy 16 [2,2,2,2,2,6] = entropy 16 [1,1,3,3,4,4] := by
  sorry

/-- Result 6. -/
theorem quotient_budget (h : ℕ) : ∃ S : Finset ℕ, S.card ≤ 2*Nat.sqrt h+1 ∧
    ∀ factors : List ℕ, factors.foldl Nat.div h ∈ S := by
  sorry

end EwensEntropyChallenge
