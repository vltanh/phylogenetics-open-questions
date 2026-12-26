module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

structure Profile where
  zero : ℕ
  ab : ℕ
  ac : ℕ
  ad : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def sites (p : Profile) := p.zero + p.ab + p.ac + p.ad + p.a + p.b + p.c + p.d

def hamming (p : Profile) :=
  (p.ac+p.ad+p.a+p.b, p.ab+p.ad+p.a+p.c, p.ab+p.ac+p.a+p.d,
   p.ab+p.ac+p.b+p.c, p.ab+p.ad+p.b+p.d, p.ac+p.ad+p.c+p.d)

def evens (k : ℕ) : Profile := ⟨1,k+1,1,1,0,0,0,0⟩

def odds (k : ℕ) : Profile := ⟨0,k,0,0,1,1,1,1⟩

def cherry (a b c d t : ℝ) := (1+a*b)*(1+c*d)+t*(a+b)*(c+d)

def model (i : Fin 3) (a b c d t : ℝ) :=
  if i = 0 then cherry a b c d t
  else if i = 1 then cherry a c b d t
  else cherry a d b c t

def votes (p : Profile) (a b c d t : ℝ) (i : Fin 3) :=
  model i a b c d t ^ p.zero * model i a b (-c) (-d) t ^ p.ab *
  model i a (-b) c (-d) t ^ p.ac * model i a (-b) (-c) d t ^ p.ad *
  model i (-a) b c d t ^ p.a * model i a (-b) c d t ^ p.b *
  model i a b (-c) d t ^ p.c * model i a b c (-d) t ^ p.d

def leader (f : Fin 3 → ℝ) (i : Fin 3) := ∀ j, f j ≤ f i

def parityGap (a b c d t : ℝ) :=
  16*a*b*c*d*t^2*(1-a^2)*(1-b^2)*(1-c^2)*(1-d^2)

def winner (z : ℝ) (p : Profile) (i : Fin 3) := votes p (1/2) (1/2) z z (1/2) i

def tiedScore (k : ℕ) (z : ℝ) (i : Fin 3) :=
  winner z (evens k) i + winner z (odds k) i

end TreeChoice
