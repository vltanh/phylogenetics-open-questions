module
public import Mathlib
@[expose] public noncomputable section
namespace Dollo
open scoped BigOperators
def mean (M : ℕ) : ℝ := M/3
def mass (n k : ℕ) (p : ℝ) := (n.choose k : ℝ) * p^k * (1-p)^(n-k)
def cdf (n r : ℕ) (p : ℝ) := ∑ k ∈ Finset.range (r+1), mass n k p
def prev (n r : ℕ) (p : ℝ) := if r = 0 then 0 else mass n (r-1) p
def poisMass (M k : ℕ) := Real.exp (-mean M) * mean M^k / k.factorial
def pois (M r : ℕ) := ∑ k ∈ Finset.range (r+1), poisMass M k
def fixed (M r n : ℕ) := cdf n r (mean M/n)
def firstFull (M : ℕ) := (4*M+2)/3
def tailSet (M r L : ℕ) := Set.range (fun j : ℕ => fixed M r (j+L))
def floorSet (M r : ℕ) := {z : ℝ | ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1/4 ∧ z = cdf ⌊mean M/σ⌋₊ r σ}
def pLine (n : ℕ) (p₀ c q : ℝ) := p₀-c*q/n
def blend (n r : ℕ) (p₀ c q : ℝ) :=
  let p := pLine n p₀ c q
  cdf n r p-q*mass n r p
def slope (p q c A B : ℝ) := (c*(1-q)-(1-p))*A + (c*q-p)*B
end Dollo
