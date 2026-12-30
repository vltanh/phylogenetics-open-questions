module

public import ThreeBlob.NetworkDefs

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

abbrev Triplet := ℝ × ℝ × ℝ

def observedArm (d : Triplet) (i : Port) :=
  let p := tripodArms d.1 d.2.1 d.2.2
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

/-- Every pair of marginal arm values occurs in one observation. -/
def Rectangular (D : Set Triplet) : Prop :=
  ∀ i j, i ≠ j → ∀ d ∈ D, ∀ f ∈ D, ∃ u ∈ D,
    observedArm u i = observedArm d i ∧ observedArm u j = observedArm f j

abbrev Free (N : Network V E) := {e : E // N.TreeArc e} → ℝ

def metric (N : Network V E) (b : E → ℝ) (l : N.Free) : E → ℝ :=
  fun e => if h : N.TreeArc e then l ⟨e,h⟩ else b e

variable [Fintype E]

def observations (N : Network V E) (l : E → ℝ) (s : V → Bool) : Triplet :=
  (N.Distance l s 0 1, N.Distance l s 0 2, N.Distance l s 1 2)

def Separated (N : Network V E) (l : E → ℝ) :=
  ∀ e, N.TreeArc e → ∀ i s t, N.Length l s i = N.Length l t i →
    N.arm s i e → N.arm t i e

variable [Fintype V]

def law (N : Network V E) (l : E → ℝ) (w : (V → Bool) → ℝ) (d : Triplet) :=
  ∑ s, if N.observations l s = d then w s else 0

def support (N : Network V E) (l : E → ℝ) (w : (V → Bool) → ℝ) :=
  {d | 0 < N.law l w d}

/-- Coefficients of the expanded tripod sums. -/
def indicator (N : Network V E) (i : Port) (s : V → Bool) (e : E) : ℝ :=
  if N.arm s i e then 1 else 0

def cov (N : Network V E) (w : (V → Bool) → ℝ) (l : E → ℝ) (i j : Port) :=
  covariance w (fun s => N.Length l s i) (fun s => N.Length l s j)

end Network

end ThreeBlob
