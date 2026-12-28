module

public import TriangleRegions.Defs

@[expose] public section

noncomputable section
namespace TriangleRegions
open scoped Classical

open Filter Set Topology

abbrev Weight := ℝ × ℝ × ℝ

def Weight.positive (w : Weight) := 0 < w.1 ∧ 0 < w.2.1 ∧ 0 < w.2.2

def Weight.scale (w : Weight) (d : Values) : Values :=
  (w.1*d.x,w.2.1*d.y,w.2.2*d.z,w.1*w.2.1*d.xy,w.1*w.2.2*d.xz,w.2.1*w.2.2*d.yz)

def Weight.inv (w : Weight) : Weight := (w.1⁻¹,w.2.1⁻¹,w.2.2⁻¹)

def inflate (t : ℝ) (d : Values) := Weight.scale (t,t,t) d

def Weight.supports (w : Weight) (m : Mode) (d : Values) :=
  ∃ p : Params, p.valid m ∧ w.scale p.observe = d

namespace Profile

variable {E : Type} [TopologicalSpace E]

def bounded (S : E → Set Weight) :=
  (∀ x, ∀ w ∈ S x, w.positive) ∧ IsCompact (closure (⋃ x, S x))

def graph (S : E → Set Weight) := {v : E × Weight | v.2 ∈ S v.1}

def accepts (S : E → Set Weight) (x : E) (d : Values) :=
  ∃ w ∈ S x, w.supports .allowed d

def limit (S : E → Set Weight) (x : E) (d : Values) :=
  ∃ w, (x,w) ∈ closure (graph S) ∧ w.positive ∧ w.supports .closed d

def contest (Y Z : E → Set Weight) (x : E) (d : Values) :=
  accepts Y x d.swapY ∨ accepts Z x d.swapZ

def identifiableAt (Y Z : E → Set Weight) (p : E × Params) :=
  ¬ contest Y Z p.1 p.2.observe

def candidate (Y Z : E → Set Weight) (x : E) (d : Values) :=
  limit Y x d.swapY ∨ limit Z x d.swapZ

end Profile

end TriangleRegions
