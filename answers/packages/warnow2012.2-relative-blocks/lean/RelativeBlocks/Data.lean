module
public import RelativeBlocks.SignDefs
public import RelativeBlocks.Input

@[expose] public noncomputable section

open scoped BigOperators Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocks

def independentCopies {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure Ω) (X : ℕ → Ω → E) : Prop :=
  iIndepFun X μ ∧ ∀ i, IdentDistrib (X i) (X 0) μ μ

def increment {Ω : Type*} (P : ℕ → Ω → ℕ) (i : ℕ) (w : Ω) : ℝ :=
  (P (i+1) w:ℝ) - P i w

def lengthLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : ℕ → Ω → ℕ) (m : ℝ) : Prop :=
  independentCopies μ (increment P) ∧ MemLp (increment P 0) 2 μ ∧
    (∫ w, increment P 0 w ∂μ) = m

def pairLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℝ) (a d c : ℝ) : Prop :=
  independentCopies μ (fun i w => (X i w,Y i w)) ∧
    MemLp (X 0) 4 μ ∧ MemLp (Y 0) 4 μ ∧
    (∫ w, X 0 w ∂μ) = 0 ∧ (∫ w, Y 0 w ∂μ) = 0 ∧
    (∫ w, X 0 w ^ 2 ∂μ) = a ∧ (∫ w, Y 0 w ^ 2 ∂μ) = d ∧
    (∫ w, X 0 w * Y 0 w ∂μ) = c

def rateFloor (m n : ℕ) : ℝ := 1 / Real.sqrt ((m:ℝ) * n)

def estimate {Ω : Type*} (ℓ P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (k : ℕ) (w : Ω) : ℝ :=
  let b := binsFor (ℓ k w)
  cosine b (measured P Y k b w) (measured Q Z k b w)

def inferred {Ω : Type*} (ℓ P Q : ℕ → Ω → ℕ) (Y Z : ℕ → Ω → ℝ) (k : ℕ) (w : Ω) : ℝ :=
  if P k w = 0 ∨ Q k w = 0 then 0
  else -Real.log (min 1 (max (rateFloor (P k w) (Q k w)) (estimate ℓ P Q Y Z k w)))

end RelativeBlocks
