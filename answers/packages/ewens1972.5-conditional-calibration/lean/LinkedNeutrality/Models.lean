module
public import LinkedNeutrality.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace LinkedNeutrality
open Finset
open scoped Classical

variable {X I : Type} [Fintype I]

def countsLaw (m : X → I → ℕ) (c : X → ℝ) (p : I → ℝ) (x : X) :=
  c x * ∏ i, (p i) ^ (m x i)

def endPair (p q : ℝ) := 6*p^2*q^2

def sidePair (p q : ℝ) := 4*p*q*(p^2+q^2)

def both (p q : ℝ) := endPair p q + sidePair p q

def margin (f u : ℝ) := f*(1-u)+(1-f)*u

def sameBits (f u r : ℝ) :=
  (1-r)*(f*(1-u)^2+(1-f)*u^2) + r*(margin f u)^2

def offBits (f u r : ℝ) := (1-r)*u*(1-u) + r*margin f u*(1-margin f u)

def grouped (d : ℝ → ℝ → ℝ) (f u r : ℝ) :=
  let a := sameBits f u r
  let b := offBits f u r
  let c := sameBits (1-f) u r
  d a c + 2*d a b + 2*d b c + d b b

def sampleTwo (d : ℝ → ℝ → ℝ) (m : ℕ) (u r : ℝ) :=
  ∑ i ∈ range (m+1), (Nat.choose m i : ℝ) * grouped d ((i:ℝ)/m) u r / 2^m

def high (m : ℕ) (u r : ℝ) :=
  sampleTwo endPair m u r / sampleTwo both m u r

end LinkedNeutrality
