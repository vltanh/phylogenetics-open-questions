module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public noncomputable section
namespace BranchNoise
open Finset Filter Topology Real
open scoped Classical

def D (x : ℝ) := x^2 + 13*x + 18

def equilibrium (x : ℝ) := (18+x) / D x

def daughter (x t : ℝ) := (2+x*exp (-(1+x/2)*t))/(2+x)

def mix (x a : ℝ) := (4 + 4*a + (10+x)*a^2) / D x

def moments (x u v w : ℝ) : Prop :=
  6*u = 2 + 4*v ∧ (3+x/2)*v = 2 + x/2*u + w ∧ (1+x)*w = 2 + x*v

def orient (z a b c d : ℝ) := z*(a+b)/2 + (1-z)*(c+d)/2

def pair {A : Type} [Fintype A] (p : A → ℝ) (s x : ℝ) :
    ℕ → (List A → ℝ) → (List A → ℝ) → ℝ
  | 0, f, g => f [] * g []
  | n+1, f, g =>
    ∑ i, ∑ j, p i * p j * orient ((1+exp (-s*x))/2)
      (pair p s x n (fun l => f (i::l)) (fun l => g (i::l)))
      (pair p s x n (fun l => f (j::l)) (fun l => g (j::l)))
      (pair p s x n (fun l => f (i::l)) (fun l => g (j::l)))
      (pair p s x n (fun l => f (j::l)) (fun l => g (i::l)))

inductive Spectrum : (ℝ → ℝ) → Prop
  | basic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Spectrum (fun x => a * exp (-b*x))
  | plus {f g} (hf : Spectrum f) (hg : Spectrum g) : Spectrum (fun x => f x + g x)

def diff (h : ℝ) (f : ℝ → ℝ) := fun x => f x - f (x+h)

def Shape (f : ℝ → ℝ) : Prop :=
  (∀ (n : ℕ) (h x : ℝ), 0 ≤ h → 0 ≤ x → 0 ≤ (diff h)^[n] f x) ∧
  (∀ x y t : ℝ, 0 ≤ x → 0 ≤ y → 2*t*f ((x+y)/2) ≤ f x + t^2*f y)

def spanMean (d s : ℝ) := 1-exp (s-d)

end BranchNoise
