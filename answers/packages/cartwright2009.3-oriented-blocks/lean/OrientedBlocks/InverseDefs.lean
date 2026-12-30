module

public import OrientedBlocks.SquareDefs

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type}

def sameObservations (count : Mass) (b c : Parameters) (e f : Emissions σ) : Prop :=
  likelihood count b e = likelihood count c f

def informative (e : Emissions σ) : Prop :=
  ∃ x y, e.shared x y ≠ e.letter x * e.letter y

def contrast (e : Emissions σ) (x x' y : σ) :=
  e.shared x y * e.letter x' - e.shared x' y * e.letter x

def deviation (e : Emissions σ) (k : WordPair σ → ℝ)
    (x x' y : σ) (u v : List σ) : ℝ :=
  k (x::u,y::v)*e.letter x' - k (x'::u,y::v)*e.letter x

def jointBlock (b : Parameters) (e : Emissions σ) (p : WordPair σ) : ℝ :=
  if p.1.length = p.2.length then b.p 0*b.p 1*b.deletion p.1.length*sharedWord e p else 0

def privatePair (b : Parameters) (e : Emissions σ) (p : WordPair σ) : ℝ :=
  insertWeight b e 0 p.1 * insertWeight b e 1 p.2

def unilateralLaw (b : Parameters) (i j : ℕ) : ℝ :=
  if i = 0 then
    if j = 0 then (1-b.p 0)*(1-b.p 1) else (1-b.p 0)*b.p 1*b.deletion j
  else if j = 0 then b.p 0*(1-b.p 1)*b.deletion i else 0

def privateLaw (b : Parameters) (i : Fin 2) (n : ℕ) : ℝ :=
  if n = 0 then 1-b.u i else b.u i*b.insertion n

def cycleLaw (b : Parameters) :=
  lengthProduct (unilateralLaw b) (fun i j => privateLaw b 0 i * privateLaw b 1 j)

def smaller (p t : WordPair σ) : Prop :=
  t.1.length+t.2.length < p.1.length+p.2.length
end OrientedBlocks
