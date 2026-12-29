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
