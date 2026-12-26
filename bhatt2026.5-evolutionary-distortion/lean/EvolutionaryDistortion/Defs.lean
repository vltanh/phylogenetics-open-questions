import Mathlib

noncomputable section
open scoped BigOperators
namespace EvolutionaryDistortion

def finiteMax {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

/-- Maximum minus minimum, with the minimum written as minus a maximum. -/
def spread {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ) : ℝ :=
  finiteMax x + finiteMax (fun i => -x i)

def tropical {I : Type*} [Fintype I] [Nonempty I] (u v : I → ℝ) : ℝ :=
  spread (fun i => u i - v i)

/-- Hilbert distance of strictly positive profiles; positivity is required in theorems. -/
def hilbert {I : Type*} [Fintype I] [Nonempty I] (p q : I → ℝ) : ℝ :=
  tropical (fun i => Real.log (p i)) (fun i => Real.log (q i))

def logKernel (f : ℝ → ℝ) (t : ℝ) : ℝ := -Real.log (f t)

def InInterval {I : Type*} (L H : ℝ) (u : I → ℝ) : Prop :=
  ∀ i, L ≤ u i ∧ u i ≤ H

def Straddles {I : Type*} (u v : I → ℝ) : Prop :=
  (∃ i, u i ≤ v i) ∧ (∃ i, v i ≤ u i)

/-- Bounds on every scalar secant, without division at coincident endpoints. -/
def SecantBounds (g : ℝ → ℝ) (L H a b : ℝ) : Prop :=
  ∀ s t, L ≤ s → s ≤ t → t ≤ H →
    a * (t-s) ≤ g t - g s ∧ g t - g s ≤ b * (t-s)

/-- Coordinates are the leaf pairs 01, 02, 12. -/
def Ultra3 (u : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ u 0 ≤ max (u 1) (u 2) ∧
    u 1 ≤ max (u 0) (u 2) ∧ u 2 ≤ max (u 0) (u 1)

def cherry (s H : ℝ) (i : Fin 3) : ℝ := if i = 0 then s else H

/-- Calibration on actual three-leaf ultrametrics with the same prescribed diameter. -/
def Calibration3 (g : ℝ → ℝ) (L H a b : ℝ) : Prop :=
  ∀ u v : Fin 3 → ℝ, Ultra3 u → Ultra3 v →
    InInterval L H u → InInterval L H v →
    finiteMax u = H → finiteMax v = H →
    a * tropical u v ≤ tropical (g ∘ u) (g ∘ v) ∧
      tropical (g ∘ u) (g ∘ v) ≤ b * tropical u v

/-- Even zero-distance shifts of three-leaf trees must remain indistinguishable. -/
def ShiftCompatible (g : ℝ → ℝ) : Prop :=
  ∀ s t c, 0 ≤ s → s ≤ t → 0 ≤ c →
    tropical (g ∘ cherry (s+c) (t+c)) (g ∘ cherry s t) = 0

def oddExtension (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 ≤ x then g x else -g (-x)

/-- The rate categories have strictly positive weights; zero-weight categories are removed. -/
structure RateMixture (J : Type*) [Fintype J] where
  weight : J → ℝ
  rate : J → ℝ
  weight_pos : ∀ j, 0 < weight j
  total_weight : ∑ j, weight j = 1
  rate_nonneg : ∀ j, 0 ≤ rate j

def RateMixture.mass {J : Type*} [Fintype J] (M : RateMixture J) (t : ℝ) : ℝ :=
  ∑ j, M.weight j * Real.exp (-M.rate j * t)

def RateMixture.moment {J : Type*} [Fintype J] (M : RateMixture J) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j, M.weight j * Real.exp (-M.rate j * t) * M.rate j ^ k

def RateMixture.effective {J : Type*} [Fintype J] (M : RateMixture J) (t : ℝ) : ℝ :=
  M.moment 1 t / M.mass t

def RateMixture.profile {J : Type*} [Fintype J] (M : RateMixture J) : ℝ → ℝ :=
  logKernel M.mass

def RateMixture.variance {J : Type*} [Fintype J] (M : RateMixture J) (t : ℝ) : ℝ :=
  (∑ j, M.weight j * Real.exp (-M.rate j * t) * (M.rate j-M.effective t)^2) / M.mass t

def RelativeError {I : Type*} (δ : ℝ) (p p' : I → ℝ) : Prop :=
  ∀ i, (1-δ) * p i ≤ p' i ∧ p' i ≤ (1+δ) * p i

def noiseWidth (δ : ℝ) : ℝ := Real.log (1+δ) - Real.log (1-δ)

def invariantKernel (t : ℝ) : ℝ := (1+Real.exp (-t))/2

def gammaProfile (α t : ℝ) : ℝ := α*Real.log (1+t/α)

def gammaKernel (α t : ℝ) : ℝ := Real.exp (-gammaProfile α t)

end EvolutionaryDistortion
