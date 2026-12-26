module

public import Mathlib

@[expose] public section

open scoped BigOperators

namespace HardPolytomy

abbrev Clade (L : Type*) := Finset L
abbrev Topology (L : Type*) := Finset (Clade L)

def retains {L : Type*} (face : Topology L) (length : Clade L → ℝ) : Prop :=
  ∀ clade ∈ face, 0 < length clade

noncomputable def normalFold {L : Type*}
    (length : Clade L → ℝ) (resolving : Fin 3 → Clade L) (j : Fin 3) : ℝ :=
  2 * length (resolving j) - ∑ k, length (resolving k)

def oneEdgeContractions {L : Type*} [DecidableEq L] (binary : Topology L) :
    Finset (Topology L) :=
  binary.image (fun edge => binary.erase edge)

noncomputable def contaminationLength (eps drift margin : ℝ) : ℝ :=
  (-(1-eps)*drift+margin)/eps

noncomputable def confidenceRadius (n : ℕ) (radius failure : ℝ) : ℝ :=
  radius / Real.sqrt n * (Real.sqrt 8 + Real.sqrt (2 * Real.log (1 / failure)))

noncomputable def foldTilt (n : ℕ) (lambda radius score : ℝ) : ℝ :=
  Real.exp (-lambda * score - (n : ℝ) * lambda^2 * radius^2 / 2)

def everEvent {Ω : Type*} (reject : Ω → ℕ → Prop) : Set Ω :=
  {sample | ∃ n, reject sample n}

end HardPolytomy
