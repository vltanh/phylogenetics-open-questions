module

public import SignedMeans.Defs

set_option autoImplicit false

@[expose] public section

namespace SignedMeansChallenge

open SignedMeans

open scoped BigOperators

theorem signed_chart_isometry (P : Core) (hP : PositiveCore P) (r : ℝ)
    (hr : 0 ≤ r) (hGuarded : Guarded P (2 * r))
    (x y : Coordinates P) (hx : AtRadius x r) (hy : AtRadius y r) :
    TowerDistance (Chart P x) (Chart P y) = Real.sqrt (DistanceSq x y) := by
  sorry

theorem signed_mean_globally_optimal (P : Core) (hP : PositiveCore P)
    (r : ℝ) (hr : 0 ≤ r) (hGuarded : Guarded P (3 * r))
    (n : Nat) (w : Fin n → ℝ) (hW : ValidWeights w)
    (x : Fin n → Coordinates P) (hx : ∀ j, AtRadius (x j) r) :
    FrechetCost P w x (Chart P (SignedMean w x)) =
        (∑ j, w j * DistanceSq (x j) (SignedMean w x)) ∧
    ∀ Y : State, WellFormed Y →
      FrechetCost P w x (Chart P (SignedMean w x)) ≤ FrechetCost P w x Y := by
  sorry

theorem signed_mean_unique_in_quotient (P : Core) (hP : PositiveCore P)
    (r : ℝ) (hr : 0 ≤ r) (hGuarded : Guarded P (3 * r))
    (n : Nat) (w : Fin n → ℝ) (hW : ValidWeights w)
    (x : Fin n → Coordinates P) (hx : ∀ j, AtRadius (x j) r)
    (Y : State) (hY : WellFormed Y)
    (hMin : FrechetCost P w x Y = FrechetCost P w x (Chart P (SignedMean w x))) :
    TowerDistance Y (Chart P (SignedMean w x)) = 0 := by
  sorry

theorem principal_chart_fit (P : Core) (hP : PositiveCore P)
    (r : ℝ) (hr : 0 ≤ r) (hGuarded : Guarded P (3 * r))
    (n : Nat) (w : Fin n → ℝ) (hW : ValidWeights w)
    (x : Fin n → Coordinates P) (hx : ∀ j, AtRadius (x j) r)
    (unit : Coordinates P) (hUnit : NormSq unit = 1)
    (hMax : ∀ v : Coordinates P, NormSq v = 1 → Rayleigh w x v ≤ Rayleigh w x unit) :
    ∀ other : Coordinates P, NormSq other = 1 →
      (∑ j, w j * (TowerDistance (Chart P (x j))
          (Chart P (affineProject (SignedMean w x) (x j) unit)))^2) ≤
      ∑ j, w j * (TowerDistance (Chart P (x j))
          (Chart P (affineProject (SignedMean w x) (x j) other)))^2 := by
  sorry

end SignedMeansChallenge
