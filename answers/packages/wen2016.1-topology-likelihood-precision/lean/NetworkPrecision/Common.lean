module

public import NetworkPrecision.Core

set_option autoImplicit false

@[expose] public section

namespace NetworkPrecision
noncomputable section
open Finset

open MeasureTheory
open scoped Classical

variable {n : ℕ} {X : Type}

/-- On a good switching history only edges above binary tree vertices require a clock. -/
def active (N : BinaryNetwork n X) (v : Vertex n) :=
  (N.parents v).length = 1 ∧ ¬∃ x, N.leaf x = v

def protectedMass (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) :=
  ∏ e : Edge N, if active N e.1.1 then 1 - Real.exp (-t e.1.1 e.1.2) else 1

def legal (γ : Vertex n → ℝ) := ∀ v, γ v ∈ Set.Icc (0 : ℝ) 1

/-- A shift on route coordinates makes the half-threshold comparison equivalent to u < γ. -/
def tilt {k : ℕ} (γ : Vertex n → ℝ) (u : Noise n k) : Noise n k := fun i =>
  if i.1 = 2 then u i + (1 / 2 - γ i.2.1) else u i

def weight (N : BinaryNetwork n X) (γ : Vertex n → ℝ) (b : Reticulation N → Bool) :=
  ∏ v, if b v then γ v.val else 1 - γ v.val

variable [Fintype X] [DecidableEq X]

def gene (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (u : Noise n (Fintype.card X)) :=
  emittedTree N t (tilt γ u) false

def mass (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (g : Clades X) :=
  ((noiseLaw n (Fintype.card X)) {u | gene N t γ u = g}).toReal

def switched (N : BinaryNetwork n X) (γ : Vertex n → ℝ) (g : Clades X) :=
  ∑ b : Reticulation N → Bool, if switchTree N b = g then weight N γ b else 0

def mean (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) :=
  ∑ g, mass N t γ g * f g

def statistic (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) (s : ℕ)
    (u : Fin s → Noise n (Fintype.card X)) :=
  (∑ j, f (gene N t γ (u j))) / (s : ℝ)

def risk (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ)
    (γ : Vertex n → ℝ) (f : Clades X → ℝ) (s : ℕ) (d : ℝ) :=
  let μ := Measure.pi fun _ : Fin s => noiseLaw n (Fintype.card X)
  (μ {u | |statistic N t γ f s u - mean N t γ f| > d}).toReal

def first (N : BinaryNetwork n X) (b : Reticulation N → Bool) (v : Vertex n) : Bool :=
  if h : (N.parents v).length = 2 then b ⟨v,h⟩ else true

def picked (N : BinaryNetwork n X) (b : Reticulation N → Bool) (v p : Vertex n) :=
  (if first N b v then (N.parents v).head? else (N.parents v).getLast?) = some p

abbrev up (N : BinaryNetwork n X) (b : Reticulation N → Bool) :=
  Relation.ReflTransGen (picked N b)

def descendants (N : BinaryNetwork n X) (b : Reticulation N → Bool) (v : Vertex n) :=
  univ.filter (fun x => up N b (N.leaf x) v)

def display (N : BinaryNetwork n X) (b : Reticulation N → Bool) : Clades X :=
  univ.filter (fun C => C ≠ ∅ ∧ ∃ v, descendants N b v = C)

def likelihood (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) {l : ℕ}
    (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ) :=
  ∏ i, mean N t (Γ i) (f i)

abbrev batchLaw (n k l : ℕ) := Measure.pi fun _ : Fin l => noiseLaw n k

def jointScore (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) {l : ℕ}
    (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ)
    (u : Fin l → Noise n (Fintype.card X)) :=
  ∏ i, f i (gene N t (Γ i) (u i))

def batchRisk (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) {l : ℕ}
    (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ) (s : ℕ) (d : ℝ) :=
  let μ := Measure.pi fun _ : Fin s => batchLaw n (Fintype.card X) l
  (μ {u | |(∑ j, jointScore N t Γ f (u j)) / (s:ℝ) - likelihood N t Γ f| > d}).toReal

def factorRisk (N : BinaryNetwork n X) (t : Vertex n → Vertex n → ℝ) {l : ℕ}
    (Γ : Fin l → Vertex n → ℝ) (f : Fin l → Clades X → ℝ) (s : ℕ) (d : ℝ) :=
  let μ := Measure.pi fun _ : Fin l => batchLaw n (Fintype.card X) s
  (μ {u | |(∏ i, statistic N t (Γ i) (f i) s (u i)) - likelihood N t Γ f| > d}).toReal

def cappedRisk {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ)
    (s : ℕ) (p d : ℝ) :=
  ((Measure.pi fun _ : Fin s => μ) {u | |(∑ j, f (u j)) / (s:ℝ) - p| > d}).toReal

def proposal (k : ℕ) : ℝ := 1 / (2:ℝ)^(k+1)

def accept (a : ℝ) (k : ℕ) : ℝ := (2*a)^k / (2 * (k.factorial : ℝ))

def pois (a : ℝ) (k : ℕ) : ℝ := Real.exp (-a) * (a^k / (k.factorial : ℝ))

end
end NetworkPrecision
