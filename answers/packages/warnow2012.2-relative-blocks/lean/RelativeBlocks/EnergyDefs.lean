module
public import Mathlib

@[expose] public noncomputable section

open scoped BigOperators Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocks

def cut (k b j : ℕ) : ℕ := j * k / b

def bin (k b j : ℕ) : Finset ℕ := Ico (cut k b j) (cut k b (j+1))

def block {Ω : Type*} (X : ℕ → Ω → ℝ) (k b : ℕ) (w : Ω) (j : ℕ) : ℝ :=
  ∑ i ∈ bin k b j, X i w

def family {Ω : Type*} (P : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ) (i : ℕ) (w : Ω) : ℝ :=
  ∑ t ∈ Ico (P i w) (P (i+1) w), Y t w

def measured {Ω : Type*} (P : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (k b : ℕ) (w : Ω) (j : ℕ) : ℝ :=
  ∑ i ∈ bin (P k w) b j, Y i w

def energy (b : ℕ) (x : ℕ → ℝ) : ℝ := ∑ j ∈ range b, x j ^ 2

def ideal {Ω : Type*} (X : ℕ → Ω → ℝ) (k b : ℕ) (w : Ω) : ℝ :=
  energy b (block X k b w)

def dotBins (b : ℕ) (x y : ℕ → ℝ) : ℝ := ∑ j ∈ range b, x j * y j

def cosine (b : ℕ) (x y : ℕ → ℝ) : ℝ :=
  dotBins b x y / Real.sqrt (energy b x * energy b y)

def families {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (v F : ℝ) : Prop :=
  iIndepFun X μ ∧ (∀ i, MemLp (X i) 4 μ) ∧
    (∀ i, (∫ w, X i w ∂μ) = 0) ∧ (∀ i, (∫ w, X i w ^ 2 ∂μ) = v) ∧
    (∀ i, (∫ w, X i w ^ 4 ∂μ) ≤ F)

end RelativeBlocks
