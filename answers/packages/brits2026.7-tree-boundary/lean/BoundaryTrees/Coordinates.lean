module

public import BoundaryTrees.Defs

set_option autoImplicit false

@[expose] public section

namespace BoundaryTrees
noncomputable section
open Finset

abbrev Signal (X : Type) := (X → Character) → ℝ

def healthy {X : Type} (U : Signal X) : Prop := U 0 = 1 ∧ ∀ g, 0 < U g

def signBit (d h : Character) : ℤ :=
  if d.1*h.1 + d.2*h.2 = 0 then 1 else -1

def chi (d h : Character) : ℝ := signBit d h

def coefficient (x : Spectrum) (d : Character) : ℝ := (4 : ℝ)⁻¹ * ∑ h, chi d h * x h

def restore (v : Spectrum) (h : Character) : ℝ := ∑ d, (chi d h - 1) * v d

variable {X : Type} [Fintype X] [DecidableEq X]

def kernel (r g : X → Character) : ℝ := ∏ x, chi (r x) (g x)

def walsh (U : Signal X) (r : X → Character) : ℝ :=
  (Fintype.card (X → Character) : ℝ)⁻¹ * ∑ g, kernel r g * U g

def index (U : Signal X) := walsh (fun g => Real.log (U g))

def atom (s : Finset X) (d : Character) : X → Character := fun x => if x ∈ s then d else 0

def factor (s : Finset X) (a : Spectrum) : Signal X := fun g => a (∑ x ∈ s, g x)

def extend (U : Signal X) (S : Finset (Finset X)) (a : Finset X → Spectrum) : Signal X :=
  fun g => U g * ∏ s ∈ S, factor s (a s) g

def trimmed (S : Finset (Finset X)) (a : Finset X → Spectrum) : Prop :=
  (∀ s ∈ S, s.Nonempty) ∧ (∀ s ∉ S, a s = identity) ∧ ∀ s, positiveNormalized (a s)

def outside (S : Finset (Finset X)) (r : X → Character) : Prop :=
  ∀ s ∈ S, ∀ d, atom s d ≠ r

def agrees (S : Finset (Finset X)) (U V : Signal X) : Prop :=
  ∀ r, r ≠ 0 → outside S r → index U r = index V r

def splitSpectrum (U : Signal X) (s : Finset X) : Spectrum :=
  fun h => Real.exp (restore (fun d => index U (atom s d)) h)

def correction (U V : Signal X) (s : Finset X) : Spectrum :=
  fun h => splitSpectrum V s h / splitSpectrum U s h

def one : Signal X := fun _ => 1

end
end BoundaryTrees
