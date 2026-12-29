module

public import ThreeBlob.MetricDefs

@[expose] public section

noncomputable section

open Finset Relation
open scoped Classical

namespace ThreeBlob

namespace Network

variable {V E : Type*} {N : Network V E} {u v x y z : V}
  {i j k : Port} {s t : V → Bool}

variable {Ω : Type*} [Fintype Ω]

def mass (w : Ω → ℝ) (A : Ω → Prop) := ∑ s, if A s then w s else 0

def avoiding (w : Ω → ℝ) (A : Ω → Prop) {m : ℕ} (ω : Fin m → Ω) :=
  ∏ a, if A (ω a) then 0 else w (ω a)

variable [Fintype E] [Fintype V]

def failure (N : Network V E) (l : E → ℝ) (w : (V → Bool) → ℝ) (m : ℕ) :=
  ∑ ω : Fin m → V → Bool,
    if (Rectangular (Set.range (N.observations l ∘ ω)) ↔ N.Star) then 0 else ∏ a, w (ω a)

def coupons (N : Network V E) (l : E → ℝ) (w : (V → Bool) → ℝ) (m : ℕ) :=
  ∑ d ∈ univ.image (N.observations l), (1 - N.law l w d)^m

end Network

end ThreeBlob
