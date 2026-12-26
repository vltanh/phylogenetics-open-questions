import Mathlib

/-!
Finite recurrences for the joint count experiment.  `d` is the number of
remaining coalescences, so the current sample has `d + 1` lineages.  `f` is
an event budget; every history counted in row `s` uses exactly `d + s`
events.  The recurrence is Griffiths--Tavare (1996), equation (9), at
constant population size.  The second coordinate propagates its derivative.
-/
noncomputable section
namespace CertifiedInformation

abbrev Jet := ℝ × ℝ
def jzero : Jet := (0, 0)
def jone : Jet := (1, 0)
def jadd (x y : Jet) : Jet := (x.1 + y.1, x.2 + y.2)
def jscale (a : ℝ) (x : Jet) : Jet := (a * x.1, a * x.2)
def jmul (x y : Jet) : Jet := (x.1 * y.1, x.2 * y.1 + x.1 * y.2)
def jmix (a : ℝ) (x y : Jet) : Jet := jadd (jscale a x) (jscale (1-a) y)

def mutation (θ : ℝ) (j : ℕ) : Jet :=
  (θ / (θ + j), j / (θ + j)^2)
def coalescence (θ : ℝ) (j : ℕ) : Jet :=
  (j / (θ + j), -(j / (θ + j)^2))
def active (d r : ℕ) : ℝ := (r : ℝ) / (d + 2)
def both (d r : ℕ) : ℝ :=
  ((r * (r-1) : ℕ) : ℝ) / (((d+2) * (d+1) : ℕ) : ℝ)

def jointF (θ : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → Jet
  | _, 0, r, s, k => if r ≤ 1 ∧ s = 0 ∧ k = r then jone else jzero
  | 0, _+1, _, _, _ => jzero
  | f+1, d+1, r, s, k =>
      if r ≤ d+2 ∧ k ≤ r then
        jadd
          (jmul (coalescence θ (d+1))
            (jmix (both d r) (jointF θ f d (r-1) s k)
              (jointF θ f d r s k)))
          (match s with
          | 0 => jzero
          | s+1 => jmul (mutation θ (d+1))
              (jmix (active d r)
                (match k with
                | 0 => jzero
                | k+1 => jointF θ f (d+1) (r-1) s k)
                (jointF θ f (d+1) r s k)))
      else jzero

def siteF (θ : ℝ) : ℕ → ℕ → ℕ → Jet
  | _, 0, s => if s = 0 then jone else jzero
  | 0, _+1, _ => jzero
  | f+1, d+1, s =>
      jadd (jmul (coalescence θ (d+1)) (siteF θ f d s))
        (match s with
        | 0 => jzero
        | s+1 => jmul (mutation θ (d+1)) (siteF θ f (d+1) s))

def joint (θ : ℝ) (d s k : ℕ) : Jet := jointF θ (d+s) d (d+1) s k
def sites (θ : ℝ) (d s : ℕ) : Jet := siteF θ (d+s) d s

def C (θ : ℝ) (d : ℕ) : ℝ := ∑ j ∈ Finset.range d, 1 / (θ + (j+1))
def den (θ z : ℝ) (j : ℕ) : ℝ := (j : ℝ) + θ * (1-z)
def G (θ z : ℝ) (d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range d, ((j+1 : ℕ) : ℝ) / den θ z (j+1)
def L (θ z : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, θ*z / den θ z (j+1)
def V (θ z : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, θ*z*(θ+(j+1)) / (den θ z (j+1))^2
def U (θ z : ℝ) (d : ℕ) : ℝ := G θ z d * L θ z d
def H (θ z : ℝ) (d : ℕ) : ℝ := G θ z d * ((L θ z d)^2 + V θ z d)
def admissible (θ z : ℝ) : Prop := 0 < θ ∧ 1 < z ∧ z < 1 + 1/θ

def prefMoment (θ z : ℝ) (f d M power : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (M+1), (s : ℝ)^power * z^s * (siteF θ f d s).1
def moment (θ z : ℝ) (d M power : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (M+1), (s : ℝ)^power * z^s * (sites θ d s).1

def fisher (x : Jet) : ℝ := x.2^2 / x.1
def jointRow (θ : ℝ) (d s : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d+2), fisher (joint θ d s k)
def siteRow (θ : ℝ) (d s : ℕ) : ℝ := fisher (sites θ d s)
def gainRow (θ : ℝ) (d s : ℕ) : ℝ := jointRow θ d s - siteRow θ d s
def partialInfo (a : ℕ → ℝ) (M : ℕ) : ℝ := ∑ s ∈ Finset.range (M+1), a s
noncomputable def fullInfo (a : ℕ → ℝ) : ℝ := sSup (Set.range (partialInfo a))
def envelope (θ : ℝ) (d s : ℕ) : ℝ :=
  (sites θ d s).1 * ((C θ d)^2 + (s : ℝ)^2 / θ^2)
def tailConstant (θ z : ℝ) (d : ℕ) : ℝ :=
  G θ z d * ((C θ d)^2 + ((L θ z d)^2 + V θ z d) / θ^2)
def errorBound (θ z : ℝ) (d M : ℕ) : ℝ := tailConstant θ z d / z^(M+1)
def alleleInfo (θ : ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, ((j+1 : ℕ) : ℝ) / (θ * (θ+(j+1))^2)

end CertifiedInformation
