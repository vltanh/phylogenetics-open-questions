module

public import OrientedBlocks.Defs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ Θ X : Type}

def continuousData [TopologicalSpace Θ] (b : Θ → Parameters) (e : Θ → Emissions σ) : Prop :=
  (∀ i, Continuous fun t => (b t).p i) ∧ (∀ i, Continuous fun t => (b t).u i) ∧
  (∀ n, Continuous fun t => (b t).deletion n) ∧ (∀ n, Continuous fun t => (b t).insertion n) ∧
  (∀ x, Continuous fun t => (e t).letter x) ∧ (∀ x y, Continuous fun t => (e t).shared x y)

def maxLoss (L : Θ → X → ℝ) (E : X → ℝ) (S : Finset X) (h : S.Nonempty) (t : Θ) :=
  S.sup' h (fun x => dist (L t x) (E x))

def minimizes (L : Θ → X → ℝ) (E : ℕ → X → ℝ) (S : ℕ → Finset X)
    (h : ∀ n, (S n).Nonempty) (a : ℕ → Θ) : Prop :=
  ∀ n t, maxLoss L (E n) (S n) (h n) (a n) ≤ maxLoss L (E n) (S n) (h n) t

def sequenceLaw (count : Mass) (b : Θ → Parameters) (e : Θ → Emissions σ)
    (t : Θ) : WordPair σ → ℝ := likelihood count (b t) (e t)
end OrientedBlocks
