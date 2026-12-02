import Mathlib

open scoped BigOperators

namespace RareTransfer

inductive Split where
  | ab_cd | ac_bd | ad_bc
  deriving DecidableEq, Fintype

inductive Method where
  | partitioned | summary | filtered
  deriving DecidableEq, Fintype

def wrong : Split := .ac_bd

abbrev Site := Fin 4 → Bool
abbrev Alignment (length : ℕ) := Fin length → Site
abbrev Edges := Fin 5 → ℝ

def rightSide (split : Split) (i : Fin 4) : Bool :=
  match split with
  | .ab_cd => decide (i = 2 ∨ i = 3)
  | .ac_bd => decide (i = 1 ∨ i = 3)
  | .ad_bc => decide (i = 1 ∨ i = 2)

def emittedSite (t : Split) (root : Bool) (flip : Fin 5 → Bool) : Site :=
  fun i => (root.xor (rightSide t i && flip 4)).xor (flip i.castSucc)

noncomputable def siteMass (t : Split) (p : Edges) (x : Site) : ℝ := by
  classical
  exact (∑ root : Bool, ∑ flip : Fin 5 → Bool,
    if emittedSite t root flip = x then
      ∏ e : Fin 5, if flip e then p e else 1 - p e
    else 0) / 2

noncomputable def locusMass {length : ℕ}
    (t : Split) (p : Edges) (x : Alignment length) : ℝ :=
  ∏ i, siteMass t p (x i)

def EdgeRates (p : Edges) : Prop :=
  ∀ e, 0 ≤ p e ∧ p e ≤ 1 / 2

noncomputable def profiledScore {length : ℕ} (t : Split) (x : Alignment length) : ℝ :=
  Real.log (sSup {q | ∃ p : Edges, EdgeRates p ∧ q = locusMass t p x})

noncomputable def optimalSplits {length : ℕ} (x : Alignment length) : Finset Split := by
  classical
  exact Finset.univ.filter (fun t => ∀ u, profiledScore u x ≤ profiledScore t x)

def Saturated {length : ℕ} (t : Split) (x : Alignment length) : Prop :=
  ∀ i, x i = rightSide t ∨ x i = (fun j => !(rightSide t j))

noncomputable def score {length : ℕ} (m : Method) (t : Split) (x : Alignment length) : ℝ := by
  classical
  exact match m with
  | .partitioned => profiledScore t x
  | .summary => if t ∈ optimalSplits x then 1 / (optimalSplits x).card else 0
  | .filtered => if Saturated t x then 1 else 0

noncomputable def branchRates (rho : ℝ) : Edges := by
  classical
  exact fun e => if e = 0 ∨ e = 2 then rho else rho ^ 3

noncomputable def baseline (length : ℕ) (rho : ℝ) (x : Alignment length) : ℝ :=
  locusMass .ab_cd (branchRates rho) x

noncomputable def methodMargin {length : ℕ} (m : Method) (t : Split)
    (x : Alignment length) : ℝ :=
  score m wrong x - score m t x

def IsLaw {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

noncomputable def expect {X : Type} [Fintype X] (p f : X → ℝ) : ℝ :=
  ∑ x, p x * f x

noncomputable def mixture {X : Type} (eta : ℝ) (p q : X → ℝ) (x : X) : ℝ :=
  (1 - eta) * p x + eta * q x

noncomputable def adverse {X : Type} (gap : X → ℝ) : ℝ :=
  sSup (Set.range (fun x => -gap x))

noncomputable def pairRadius {X : Type} [Fintype X] (p gap : X → ℝ) : ℝ :=
  expect p gap / (expect p gap + adverse gap)

noncomputable def oneSiteGap (rho : ℝ) : ℝ :=
  (1 - 2 * rho ^ 3) * rho ^ 2 * (1 - rho + rho ^ 4)

noncomputable def transferChance (intensity : ℝ) : ℝ :=
  1 - Real.exp (-intensity)

noncomputable def lociMass {X : Type} {k : ℕ} (p : Fin k → X → ℝ)
    (xs : Fin k → X) : ℝ := ∏ i, p i (xs i)

noncomputable def failingMass {X T : Type} [Fintype X] {k : ℕ}
    (p : Fin k → X → ℝ) (gap : Fin k → T → X → ℝ) (target : T) : ℝ := by
  classical
  exact ∑ xs : (Fin k → X),
    if ∃ t, t ≠ target ∧ (∑ i, gap i t (xs i)) ≤ 0 then lociMass p xs else 0

end RareTransfer

namespace RareTransferChallenge

open RareTransfer

theorem worst_margin {X : Type} [Fintype X] [Nonempty X]
    (p g : X → ℝ) (hp : IsLaw p) (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ q : X → ℝ, IsLaw q →
      (1 - eta) * expect p g - eta * adverse g ≤ expect (mixture eta p q) g) ∧
    ∃ q : X → ℝ, IsLaw q ∧
      expect (mixture eta p q) g = (1 - eta) * expect p g - eta * adverse g := by
  sorry

theorem sharp_radius {X T : Type} [Fintype X] [Nonempty X]
    (p : X → ℝ) (hp : IsLaw p) (g : T → X → ℝ) (target : T)
    (positive : ∀ t, t ≠ target → 0 < expect p (g t))
    (adversePositive : ∀ t, t ≠ target → 0 < adverse (g t))
    (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ (q : X → ℝ), IsLaw q → ∀ t, t ≠ target → 0 < expect (mixture eta p q) (g t))
      ↔ ∀ t, t ≠ target → eta < pairRadius p (g t) := by
  sorry

theorem rate_threshold {X : Type} [Fintype X] [Nonempty X]
    (p g : X → ℝ) (hp : IsLaw p) (positive : 0 < expect p g)
    (adversePositive : 0 < adverse g) (intensity : ℝ) (nonnegative : 0 ≤ intensity)
    (belowThreshold : intensity < Real.log (1 + expect p g / adverse g)) :
    ∀ q : X → ℝ, IsLaw q →
      0 < expect (mixture (transferChance intensity) p q) g := by
  sorry

theorem finite_sample_bound {X : Type} [Fintype X] {k : ℕ}
    (p : Fin k → X → ℝ) (laws : ∀ i, IsLaw (p i))
    (g : Fin k → Split → X → ℝ) (target : Split)
    (gamma C : ℝ) (positiveGap : 0 < gamma) (positiveBound : 0 < C)
    (meanBound : ∀ i t, t ≠ target → gamma ≤ expect (p i) (g i t))
    (rangeBound : ∀ i t x, t ≠ target → |g i t x| ≤ C) :
    failingMass p g target ≤ 2 * Real.exp (-(k : ℝ) * gamma^2 / (2 * C^2)) := by
  sorry

theorem one_site_radius (rho : ℝ) (positiveRho : 0 < rho) (smallRho : rho < 1 / 2)
    (m : Method) (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ q : Alignment 1 → ℝ, IsLaw q → ∀ t, t ≠ wrong →
      0 < expect (mixture eta (baseline 1 rho) q) (methodMargin m t))
      ↔ eta < oneSiteGap rho / (1 + oneSiteGap rho) := by
  sorry

end RareTransferChallenge
