import Mathlib

set_option autoImplicit false

namespace SpacedBayes

/-- The finite placement parameter can be a tree edge, or an edge and length grid point. -/
structure Model (E O : Type*) [Fintype E] [Fintype O] where
  prior : E → ℚ
  law : E → O → ℚ
  prior_nonneg : ∀ e, 0 ≤ prior e
  law_nonneg : ∀ e o, 0 ≤ law e o
  prior_normalized : (∑ e, prior e) = 1
  law_normalized : ∀ e, (∑ o, law e o) = 1

variable {E O : Type*} [Fintype E] [Fintype O]

def joint (m : Model E O) (e : E) (o : O) : ℚ := m.prior e * m.law e o

def evidence (m : Model E O) (o : O) : ℚ := ∑ e, joint m e o

def posterior (m : Model E O) (e : E) (o : O) : ℚ :=
  joint m e o / evidence m o

/-- For a two-edge model the overlap is twice the equal-prior Bayes error. -/
def overlap {X : Type*} [Fintype X] (p q : X → ℚ) : ℚ :=
  ∑ x, min (p x) (q x)

/-- One trial has no hit, a retained matching hit, or a retained mismatch. -/
def noHit (s : ℚ) : ℚ := 1 - s
def hitMatch (s p : ℚ) : ℚ := s * (1-p)
def hitMismatch (s p : ℚ) : ℚ := s * p

def sample0 : Fin 3 → ℚ := fun i =>
  if i = 0 then 3/4 else if i = 1 then 3/16 else 1/16

def sample1 : Fin 3 → ℚ := fun i =>
  if i = 0 then 1/4 else if i = 1 then 3/8 else 3/8

def pairOverlap : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    min (sample0 i * sample0 j) (sample1 i * sample1 j)

def countOverlap : ℚ :=
  min (9/16) (1/16) + min (3/8) (3/8) + min (1/16) (9/16)

/-- Distance-only fibres correspond to no hit, fraction zero, fraction one, fraction 1/2. -/
def distanceOverlap : ℚ :=
  min (9/16) (1/16) + min (81/256) (84/256) +
    min (25/256) (84/256) + min (6/256) (72/256)

def retained (A : Finset ℕ) (N : ℕ → ℕ) := ∑ x ∈ A, N x

def differences (A : Finset ℕ) (N : ℕ → ℕ) := ∑ x ∈ A, x * N x

def binMass (p : ℚ) (d x : ℕ) := (d.choose x : ℚ)*p^x*(1-p)^(d-x)

def histFactor (s p : ℚ) (d B : ℕ) (A : Finset ℕ) (M Q : ℕ) :=
  (1-s*(∑ x ∈ A, binMass p d x))^(B-M) * s^M * p^Q * (1-p)^(d*M-Q)

def smoothWeight (N b : E → ℚ) (e : E) := (N e+b e)/(∑ g, (N g+b g))

def lowerMass (H score : E → ℚ) (e : E) :=
  ∑ g ∈ Finset.univ.filter (fun g => score g ≤ score e), H g

def leaveP (H b : E → ℚ) (e : E) :=
  lowerMass H (fun g => H g+b g) e / ∑ g, H g

def queryP (N b : E → ℚ) (e : E) :=
  (1 + ∑ g ∈ Finset.univ.filter (fun g => N g+b g ≤ N e+b e+1), N g) /
    (1 + ∑ g, N g)

def heldOut [DecidableEq E] (H : E → ℚ) (e g : E) := H g - if g=e then 1 else 0

def excluded [DecidableEq E] (H b : E → ℚ) (δ : ℚ) :=
  Finset.univ.filter (fun e => queryP (heldOut H e) b e ≤ δ)

def hits (x y : Fin 3) : Fin 3 :=
  if x = 0 then (if y = 0 then 0 else 1) else (if y = 0 then 1 else 2)

def mismatches (x y : Fin 3) : Fin 3 :=
  if x = 2 then (if y = 2 then 2 else 1) else (if y = 2 then 1 else 0)

def rate (x y : Fin 3) : Fin 4 :=
  if hits x y = 0 then 0 else if mismatches x y = 0 then 1
  else if mismatches x y = hits x y then 2 else 3

def grouped {X : Type} [DecidableEq X] (f : Fin 3 → Fin 3 → X)
    (p : Fin 3 → ℚ) (z : X) : ℚ :=
  ∑ x, ∑ y, if f x y = z then p x * p y else 0

def labelMass (a : O → E) (μ : O → ℚ) (e : E) [DecidableEq E] : ℚ :=
  ∑ o ∈ Finset.univ.filter (fun o => a o = e), μ o

end SpacedBayes
