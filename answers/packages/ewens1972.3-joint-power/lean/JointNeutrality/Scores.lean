module
public import JointNeutrality.Models
import Mathlib.Tactic
@[expose] public noncomputable section
namespace JointNeutrality
open Finset
open scoped Classical

structure Scores where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

def severe (p q : Scores) :=
  p.b * q.a > q.b * p.a ∧ p.c * q.a > q.c * p.a ∧ p.d * q.a > q.d * p.a ∧
  p.e * q.a > q.e * p.a

def grouped (p q : Scores) :=
  let x := p.a+p.e
  let y := q.a+q.e
  p.b*y > q.b*x ∧ p.c*y > q.c*x ∧ p.d*y > q.d*x ∧
  (p.c+p.d)*(y+q.b) > (q.c+q.d)*(x+p.b) ∧
  (p.b+p.d)*(y+q.c) > (q.b+q.d)*(x+p.c)

def separateLoci (t : ℝ) : Scores :=
  let x := 4*t+4*t^3
  let y := 6*t^2
  ⟨2*x^2,2*x*y,2*x*y,y^2,2*x^2⟩

def counts (t i : ℝ) :=
  (4*(t*i)*(4-i)^3, 6*(t*i)^2*(4-i)^2, 4*(t*i)^3*(4-i))

def founder (t : ℝ) (k : ℕ) :=
  (4*t*(2*t+2)^k*(3*t+1)^k, 3*t^2*(t+3)^k*(3*t+1)^k, 4*t^3*(t+3)^k*(2*t+2)^k)

def sequence (t : ℝ) : Scores :=
  let (x,y,z) := founder t 4
  let (u,v,w) := counts t 1
  let (r,s,h) := counts t 2
  let (i,j,k) := counts t 3
  ⟨x*u+z*k, x*v+z*j, y*(r+h), y*s, x*w+z*i⟩

def sisters (t : ℝ) : Scores :=
  let (x,y,z) := founder t 8
  let (u,v,w) := counts t 1
  let (r,s,h) := counts t 2
  let (i,j,k) := counts t 3
  let same := x*(u^2+w^2)+y*(r^2+h^2)+z*(i^2+k^2)
  let side := x*(u+w)*v+y*(r+h)*s+z*(i+k)*j
  let even := x*v^2+y*s^2+z*j^2
  let diff := 2*(x*u*w+y*r*h+z*i*k)
  ⟨same,side,side,even,diff⟩

end JointNeutrality
