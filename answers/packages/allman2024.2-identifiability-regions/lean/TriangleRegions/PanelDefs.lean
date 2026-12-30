module

public import TriangleRegions.ProfileDefs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

namespace Profile

variable {A B C : Type}

/-- Pair-dependent factors in physical block order. -/
abbrev Panel (A B C : Type) := (A → ℝ) × (B → ℝ) × (C → ℝ)

def Panel.pos (v : Panel A B C) :=
  (∀ i, 0 < v.1 i) ∧ (∀ j, 0 < v.2.1 j) ∧ (∀ k, 0 < v.2.2 k)

def Panel.read (v : Panel A B C) (d : Values) (i : A) (j : B) (k : C) :=
  Weight.scale (v.1 i,v.2.1 j,v.2.2 k) d

def Panel.mult (v : Panel A B C) (w : Weight) : Panel A B C :=
  (fun i => v.1 i*w.1,fun j => v.2.1 j*w.2.1,fun k => v.2.2 k*w.2.2)

def weights (v : Panel A B C) (T : Set (Panel A B C)) :=
  {w : Weight | w.positive ∧ v.mult w ∈ T}

end Profile

end TriangleRegions
