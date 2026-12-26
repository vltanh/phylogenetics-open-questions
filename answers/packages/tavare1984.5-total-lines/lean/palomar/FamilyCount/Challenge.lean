module
public import Mathlib
@[expose] public noncomputable section
-- BEGIN SHARED DEFINITIONS
namespace FamilyCount
open scoped BigOperators

def rate (θ : ℝ) (j : ℕ) := (j:ℝ)*(j-1+θ)/2
def freeze (θ : ℝ) (j : ℕ) := θ/((j:ℝ)-1+θ)

/-- Sum over independent Boolean marks, in descending-rank order. -/
def markAverage : List ℝ → (ℕ → ℝ) → ℝ
  | [], f => f 0
  | q::qs, f => (1-q)*markAverage qs f + q*markAverage qs (fun k => f (k+1))

def futureLoss (qs : List ℝ) := (qs.map (fun q => 1-q)).sum

def moment (n : ℕ) (θ : ℝ) :=
  ∏ i ∈ Finset.range n, rate θ (i+3)/(rate θ (i+3)-rate θ 2)

def prefactor (n : ℕ) (θ : ℝ) :=
  (n:ℝ)*(n-1)*(θ+2)*(θ+3)/(2*(θ+1)*(n+θ)*(n+θ+1))

/-- Exact tick-count normalizer and unnormalized geometric remainder bound. -/
def poissonWeight (μ : ℝ) (k : ℕ) := μ^k/(k.factorial:ℝ)
def tailBound (μ : ℝ) (r : ℕ) :=
  poissonWeight μ (r+1)/(1-μ/(r+2))

end FamilyCount
-- END SHARED DEFINITIONS

namespace FamilyCountChallenge
open FamilyCount
open scoped BigOperators

theorem mark_pgf (qs : List ℝ) (b : ℕ) (z : ℝ) :
    markAverage qs (fun k => z^(b+k)) = z^b*(qs.map (fun q => 1-q+q*z)).prod := by sorry

theorem identity (qs : List ℝ) :
    markAverage qs (fun k => if k=0 then 1 else 0) = (qs.map (fun q => 1-q)).prod := by sorry

theorem pair_identity (θ t : ℝ) (hθ : 0 ≤ θ) :
    (1-Real.exp (-(rate θ 2)*t))*(1-freeze θ 2) =
      (1-Real.exp (-(1+θ)*t))/(1+θ) := by sorry

theorem mean_loss (qs : List ℝ) :
    (qs.length:ℝ) - markAverage qs (fun k => (k:ℝ)) = futureLoss qs := by sorry

theorem coupling_lower {Ω : Type*} [Fintype Ω] (p x y : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i*x i) - (∑ i, p i*y i) ≤ ∑ i, p i*|x i-y i| := by sorry

theorem monotone_coupling {Ω : Type*} [Fintype Ω] (p x y : Ω → ℝ) (h : ∀ i, y i ≤ x i) :
    (∑ i, p i*|x i-y i|) = (∑ i, p i*x i) - ∑ i, p i*y i := by sorry

theorem mean_displacement (a : ℕ → ℝ) (future : ℕ → List ℝ) (n : ℕ) :
    (∑ b ∈ Finset.range n, a b*((future b).length -
      markAverage (future b) (fun k => (k:ℝ)))) =
    ∑ b ∈ Finset.range n, a b*futureLoss (future b) := by sorry

theorem rate_factor (θ : ℝ) (k : ℕ) :
    rate θ (k+3)-rate θ 2 = ((k:ℝ)+1)*(k+4+θ)/2 := by sorry

theorem moment_closed (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    moment k θ = ((k:ℝ)+2)*(k+1)*(θ+2)*(θ+3)/
      (2*(θ+k+2)*(θ+k+3)) := by sorry

theorem asymptotic_coefficient (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    (1-freeze θ 2)*moment k θ = prefactor (k+2) θ := by sorry

theorem mixture_error (z u d T : ℝ) (hz : 0<z) (hu : 0≤u) (huT : u≤T)
    (hd : |d|≤1) : |u/(z+u)*d| ≤ T/(z+T) := by sorry

theorem geometric_certificate (mass r : ℝ) (h : 0≤r) (hr : r<1) (a : ℕ → ℝ)
    (hbound : ∀ k, a k ≤ mass*r^k) (ha : Summable a) (hm : 0 ≤ mass) :
    ∑' k, a k ≤ mass/(1-r) := by sorry

end FamilyCountChallenge
