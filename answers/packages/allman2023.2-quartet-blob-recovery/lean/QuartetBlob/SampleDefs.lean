module

public import QuartetBlob.ChartDefs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

@[expose] public section

namespace QuartetBlob

open Finset

noncomputable section

abbrev Triple := Fin 3 → ℝ

def AboveMin (p : Triple) (j : Fin 3) := ∃ k, p k < p j

def Inferred (t : ℝ) (S : Triple) (j : Fin 3) := ∃ k, S k + t < S j

def Margin (p : Triple) (m : ℕ) (t : ℝ) :=
  ∀ j, AboveMin p j → ∃ k, (m:ℝ) * p k + 2*t < (m:ℝ) * p j

def Stable (p S : Triple) (m : ℕ) (t : ℝ) :=
  ∀ j k, (S j - (m:ℝ) * p j) - (S k - (m:ℝ) * p k) ≤ t

def hit (x j : Fin 3) : ℝ := if x = j then 1 else 0

variable {I Ω : Type} [Fintype Ω] {m : ℕ}

abbrev Sample (I Ω : Type) (m : ℕ) := I → Fin m → Ω → Fin 3

def countRows (D : Sample I Ω m) (i : I) (w : Ω) : Triple :=
  fun j => ∑ r, hit (D i r w) j

structure LocusLaw (w : Ω → ℝ) (D : Sample I Ω m) (p : I → Triple) : Prop where
  positive : ∀ x, 0 ≤ w x
  mass : ∑ x, w x = 1
  normalized : ∀ i, p i 0 + p i 1 + p i 2 = 1
  marginal : ∀ i r j, ∑ x, w x * hit (D i r x) j = p i j
  joint : ∀ i r s j, r ≠ s → ∑ x, w x * hit (D i r x) j * hit (D i s x) j = (p i j)^2

def mistake (t : ℝ) (D : Sample I Ω m) (p : I → Triple) (x : Ω) :=
  ∃ i j, ¬ (Inferred t (countRows D i x) j ↔ AboveMin (p i) j)

def errorMass (w : Ω → ℝ) (D : Sample I Ω m) (p : I → Triple) (t : ℝ) : ℝ := by
  classical
  exact ∑ x, if mistake t D p x then w x else 0

variable {n : ℕ} [NeZero n]

abbrev Estimator (n m : ℕ) := (Fin m → Support n) → Oracle (Gap n)

def cycleCenter (n : ℕ) [NeZero n] (which : Bool) : Gap n :=
  if which then nextGap 0 else 0

def treeTrial (n : ℕ) [NeZero n] (which rare : Bool) : Support n :=
  cycleSplits (if rare then (if which then nextGap (nextGap 0) else 0) else nextGap 0)

def trialMass (t : ℝ) (sample : Fin m → Bool) : ℝ :=
  ∏ j, if sample j then t else 1-t

def supportRisk (est : Estimator n m) (which : Bool) (t : ℝ) : ℝ := by
  classical
  exact ∑ sample : Fin m → Bool,
    if ValidRows (est (fun i => treeTrial n which (sample i)))
      (displayedCycleSplits (cycleCenter n which)) then 0 else trialMass t sample

end

end QuartetBlob
