module
public import RelativeBlocks.EnergyDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocks

def orthogonal {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ i j, Integrable (fun w => Y i w * Y j w) ν ∧
    (∫ w, Y i w * Y j w ∂ν) = if i = j then ν.real Set.univ else 0

def history {Ω : Type*} (P : ℕ → Ω → ℕ) (k : ℕ) (w : Ω) (i : Fin (k+1)) : ℕ := P i.val w

def signModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ) : Prop :=
  (∀ w, P 0 w = 0 ∧ Monotone (fun i => P i w)) ∧
    (∀ k, Measurable (history P k)) ∧
    ∀ k a, orthogonal (μ.restrict {w | history P k w = a}) Y

def discrepancy {Ω : Type*} (P : ℕ → Ω → ℕ) (Y : ℕ → Ω → ℝ)
    (k b : ℕ) (w : Ω) : ℝ :=
  energy b (measured P Y k b w - block (family P Y) k b w)

def closeCuts (k b : ℕ) (P : ℕ → ℕ) (D : ℝ) : Prop :=
  ∀ j ≤ b, |(cut (P k) b j:ℝ) - P (cut k b j)| ≤ D

def mismatch {Ω : Type*} (R : ℕ → ℕ) (k b : ℕ) (Y : ℕ → Ω → ℝ) (w : Ω) (j : ℕ) : ℝ :=
  (∑ i ∈ bin (R k) b j, Y i w) -
    ∑ i ∈ Ico (R (cut k b j)) (R (cut k b (j+1))), Y i w

end RelativeBlocks
