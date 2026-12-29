module
public import Mathlib
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {X Y I : Type} [Fintype X] [Fintype I]

def mean (w f : I → ℝ) := ∑ i, w i*f i
def law (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def score (p Q : I → ℝ) := mean p (fun x => Real.log (Q x))
def marginal (p : I → ℝ) (s : I → Y) (y : Y) :=
  ∑ i, if s i = y then p i else 0

def q (X : Type) [Fintype X] := (Fintype.card X : ℝ)
def K (m : ℝ) (a b : X) := (1-m)/q X + if a=b then m else 0
def D (m : ℝ) (X : Type) [Fintype X] :=
  q X*m / ((1-m)*(1+(q X-1)*m))
def pull (t m : ℝ) (a z : X) :=
  ∑ b, K t a b * K m z b / K m a b

def cov (w t u : I → ℝ) :=
  mean w (fun i => t i * u i) - mean w t * mean w u

def base (m n : ℝ) (a b d : X) := K m a b * K n a d
def switched (m n : ℝ) (b d : X) := (∑ a : X, base m n a b d) / q X
def excess (m n : ℝ) (x : X × X × X) :=
  switched m n x.2.1 x.2.2 / base m n x.1 x.2.1 x.2.2 - 1

def star (w t u : I → ℝ) (x : X × X × X) :=
  mean w (fun i => base (t i) (u i) x.1 x.2.1 x.2.2) / q X

def model (m n : ℝ) (x : X × X × X) := base m n x.1 x.2.1 x.2.2 / q X
def joint (m : ℝ) (x : X × X) := K m x.1 x.2 / q X
def wrong (m n δ : ℝ) (x : X × X × X) :=
  (1-δ)*model m n x + δ*switched m n x.2.1 x.2.2 / q X

def liftLaw (p : I → ℝ) (e : I → Y) (y : Y) := marginal p e y

def separable (Q : I → ℝ) (s : I → X) (t : I → Y) (r : ℝ) [Fintype Y] :=
  ∃ μ ν, law μ ∧ law ν ∧ ∀ i, Q i ≤ r*μ (s i)*ν (t i)

end MixtureRisk
