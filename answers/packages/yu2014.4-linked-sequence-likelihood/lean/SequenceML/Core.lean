module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

@[expose] public section

namespace SequenceML
noncomputable section
open Finset
open scoped Classical

abbrev Bit := ZMod 2
abbrev Base := Bit × Bit
abbrev Strand (s : ℕ) := Fin s → Base
abbrev Alignment (n s : ℕ) := Fin n → Strand s
abbrev Block (n : ℕ) := Fin n → Bit
abbrev Forest (n : ℕ) := List (Block n)
abbrev Trace (n : ℕ) := List (Block n × ℝ)
abbrev Poly (P : Type) := MvPolynomial P ℚ

variable {n s : ℕ} {P : Type}

def sign (r x : Base) : ℚ := if r.1*x.1 + r.2*x.2 = 0 then 1 else -1

def chars (r x : Strand s) : ℚ := ∏ j, sign (r j) (x j)

def phase (r x : Alignment n s) : ℚ := ∏ i, chars (r i) (x i)

def mismatch (r : Strand s) : ℕ := ∑ j, if r j = 0 then 0 else 1

def freq (r : Alignment n s) (b : Block n) : Strand s := ∑ i, b i • r i

def degree (r : Alignment n s) (b : Block n) : ℕ := mismatch (freq r b)

def translate (b : Block n) (z : Strand s) (x : Alignment n s) : Alignment n s :=
  fun i => x i + b i • z

def jc (v : ℝ) (x : Base) : ℝ := (1-v)/4 + if x = 0 then v else 0

def increments (v : ℝ) (z : Strand s) := ∏ i, jc v (z i)

def walk (x : Alignment n s) : Trace n → Alignment n s → ℝ
  | [], y => if x = y then 1 else 0
  | (b,t) :: tr, y => ∑ z, increments (Real.exp (-t)) z * walk x tr (translate b z y)

def siteWalk (x : Fin n → Base) : Trace n → (Fin n → Base) → ℝ
  | [], y => if x = y then 1 else 0
  | (b,t) :: tr, y => ∑ z : Base, jc (Real.exp (-t)) z * siteWalk x tr (fun i => y i + b i • z)

def siteDensity (x : Fin n → Base) (tr : Trace n) : ℝ :=
  (∑ z : Base, siteWalk x tr (fun _ => z)) / 4

def density (x : Alignment n s) (tr : Trace n) : ℝ :=
  (∑ z : Strand s, walk x tr (fun _ => z)) / (4 : ℝ)^s

def moment (r : Alignment n s) (tr : Trace n) : ℝ :=
  (tr.map fun bt => Real.exp (-(degree r bt.1 : ℝ)*bt.2)).prod

def linearWeight (x r : Alignment n s) : ℚ :=
  if ∑ i, r i = 0 then phase r x / ((4:ℚ)^s)^n else 0

def evaluate (x : P → ℝ) : Poly P →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) x

end
end SequenceML
