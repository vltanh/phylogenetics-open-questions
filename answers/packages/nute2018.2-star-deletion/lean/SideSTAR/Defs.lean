module
public import Mathlib
@[expose] public noncomputable section
namespace SideSTAR
open Finset
open scoped Classical

def bin (p : ℝ) (m k : ℕ) := p^k * (1-p)^(m-k) * m.choose k

def expect (p : ℝ) (w : ℕ → ℝ) (m : ℕ) :=
  ∑ k ∈ range (m+1), bin p m k * w k

def usual (k : ℕ) : ℝ := if k = 0 then 0 else 1

def fixWeight (p : ℝ) (k : ℕ) := 1 - ((p-1)/p)^k

def ab (x y : ℝ) := x + y/3

def ac (x : ℝ) := x + x/3

def q (N d i j : ℝ) := (N-2)*d-i-j

def join (a b c : ℝ) := (a+b-c)/2

def mean (a b t : ℝ) := t*a+(1-t)*b

def four (p D u v : ℝ) := p^2*D+p*(1-p)*(u+v)

def cross (u v : ℝ) := -((u*(1-v)+(1-u)*v)/3+u*v*(5/9))

def gap (p : ℝ) := p*(1-p)/3

def long (δ : ℝ) := 2*Real.log (10000/δ)

def sampleAvg (Z : ℕ → ℝ) (n : ℕ) :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, Z i

end SideSTAR
