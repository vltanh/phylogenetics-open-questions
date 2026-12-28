module

public import RateThreshold.Defs

@[expose] public section
namespace RateThreshold
noncomputable section
open Finset

def Near (a e x : ℝ) : Prop := |x-a| ≤ e

def Internal {ι : Type*} (A : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (a b : ℝ), (∀ i, x i ∈ Set.Icc a b) → A x ∈ Set.Icc a b

def five (x : Fin 5 → ℝ) : ℝ := (x 0 - x 1 + x 2 - x 3 + x 4) / 2

def extendPair {ι : Type*} (A : (ι → ℝ) → ℝ) (x : ι → Fin 5 → ℝ) :=
  max 0 (A (fun i => five (x i)))

def extendSix {ι κ : Type*} (A : (ι → ℝ) → ℝ) (B : (κ → ℝ) → ℝ)
    (x y : ι → ℝ) (u v : κ → ℝ) :=
  min (A (fun i => x i - y i)) (B (fun i => u i - v i))

def saturatedMean (n K : ℝ) : ℝ := (10-n)*K/2

def residual (t : ℝ) {p m : ℕ} (pairs : Fin p → ℝ) (large : Fin m → ℝ) :=
  t - (∑ i, pairs i) - ∑ i, large i

def retained (W D c : ℝ) (active : Prop) := active ∧ c * D ≤ W

def passes {ι : Type*} (W : ι → ℝ) (D c : ℝ) (active truth : ι → Prop) :=
  ∀ i, truth i ↔ retained (W i) D c (active i)

def survivingPairs (s : Fin 4 → Bool) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j ∧ s i ∧ s j then (1:ℝ) else 0

end
end RateThreshold
