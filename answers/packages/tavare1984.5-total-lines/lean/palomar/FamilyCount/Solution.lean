module
public import FamilyCount.Laws
public noncomputable section

namespace FamilyCountChallenge
open FamilyCount
open scoped BigOperators

theorem mark_pgf (qs : List ℝ) (b : ℕ) (z : ℝ) :
    markAverage qs (fun k => z^(b+k)) = z^b*(qs.map (fun q => 1-q+q*z)).prod :=
  FamilyCount.mark_pgf qs b z

theorem identity (qs : List ℝ) :
    markAverage qs (fun k => if k=0 then 1 else 0) = (qs.map (fun q => 1-q)).prod :=
  FamilyCount.identity qs

theorem pair_identity (θ t : ℝ) (hθ : 0 ≤ θ) :
    (1-Real.exp (-(rate θ 2)*t))*(1-freeze θ 2) =
      (1-Real.exp (-(1+θ)*t))/(1+θ) :=
  FamilyCount.pair_identity θ t hθ

theorem mean_loss (qs : List ℝ) :
    (qs.length:ℝ) - markAverage qs (fun k => (k:ℝ)) = futureLoss qs :=
  FamilyCount.mean_loss qs

theorem coupling_lower {Ω : Type*} [Fintype Ω] (p x y : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i*x i) - (∑ i, p i*y i) ≤ ∑ i, p i*|x i-y i| :=
  FamilyCount.coupling_lower p x y hp

theorem monotone_coupling {Ω : Type*} [Fintype Ω] (p x y : Ω → ℝ) (h : ∀ i, y i ≤ x i) :
    (∑ i, p i*|x i-y i|) = (∑ i, p i*x i) - ∑ i, p i*y i :=
  FamilyCount.monotone_coupling p x y h

theorem mean_displacement (a : ℕ → ℝ) (future : ℕ → List ℝ) (n : ℕ) :
    (∑ b ∈ Finset.range n, a b*((future b).length -
      markAverage (future b) (fun k => (k:ℝ)))) =
    ∑ b ∈ Finset.range n, a b*futureLoss (future b) :=
  FamilyCount.mean_displacement a future n

theorem rate_factor (θ : ℝ) (k : ℕ) :
    rate θ (k+3)-rate θ 2 = ((k:ℝ)+1)*(k+4+θ)/2 :=
  FamilyCount.rate_factor θ k

theorem moment_closed (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    moment k θ = ((k:ℝ)+2)*(k+1)*(θ+2)*(θ+3)/
      (2*(θ+k+2)*(θ+k+3)) :=
  FamilyCount.moment_closed θ hθ k

theorem asymptotic_coefficient (θ : ℝ) (hθ : 0 ≤ θ) (k : ℕ) :
    (1-freeze θ 2)*moment k θ = prefactor (k+2) θ :=
  FamilyCount.asymptotic_coefficient θ hθ k

theorem mixture_error (z u d T : ℝ) (hz : 0<z) (hu : 0≤u) (huT : u≤T)
    (hd : |d|≤1) : |u/(z+u)*d| ≤ T/(z+T) :=
  FamilyCount.mixture_error z u d T hz hu huT hd

theorem geometric_certificate (mass r : ℝ) (h : 0≤r) (hr : r<1) (a : ℕ → ℝ)
    (hbound : ∀ k, a k ≤ mass*r^k) (ha : Summable a) (hm : 0 ≤ mass) :
    ∑' k, a k ≤ mass/(1-r) :=
  FamilyCount.geometric_certificate mass r h hr a hbound ha hm

end FamilyCountChallenge
