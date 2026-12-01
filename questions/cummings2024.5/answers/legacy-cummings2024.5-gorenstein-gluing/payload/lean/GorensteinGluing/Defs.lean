import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Group.Hom.Basic

import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Polynomial.Coeff
/-!
Elementary definitions for the new part of the gluing argument.
The published identifications of a normal semigroup's canonical module and
of the sunlet degenerations are external mathematical inputs, not axioms here.
-/

namespace GorensteinGluing

/-- Elements obtained as finite sums of the displayed degree-one rays. -/
def Generated {P M : Type*} [AddCommMonoid M] (ray : P → M) (x : M) : Prop :=
  ∃ ps : List P, x = (ps.map ray).sum

/-- The translate which the normal-semigroup canonical-module theorem identifies
with interior lattice points, when `base` is the published canonical generator. -/
def CanonicalTranslate {P M : Type*} [AddCommMonoid M]
    (ray : P → M) (base x : M) : Prop :=
  ∃ r : M, Generated ray r ∧ x = base + r

/-- A source block has a nonnegative bidegree, positive in total degree. -/
structure Bigrading (M : Type*) [AddCommMonoid M] where
  zero : M →+ ℕ
  one : M →+ ℕ
  positive : ∀ x : M, zero x + one x = 0 → x = 0

namespace Bigrading

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

def total (d : Bigrading M) (x : M) : ℕ := d.zero x + d.one x

def Compatible (d : Bigrading M) (e : Bigrading N) (p : M × N) : Prop :=
  d.zero p.1 = e.zero p.2 ∧ d.one p.1 = e.one p.2

def ShiftedFiber (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) (p : M × N) : Prop :=
  ∃ x : M, ∃ y : N, p = (u + x, v + y) ∧ d.Compatible e p

/-- The explicit additive condition for one translate to generate this module.
This is not a definition or replacement of the ring-theoretic Gorenstein property. -/
def GeneratedByOne (d : Bigrading M) (e : Bigrading N)
    (u : M) (v : N) : Prop :=
  ∃ z : M × N, d.ShiftedFiber e u v z ∧
    ∀ p : M × N, d.ShiftedFiber e u v p →
      ∃ r : M × N, d.Compatible e r ∧ p = z + r

end Bigrading

/-- State-one degree of a canonical block generator at this port. -/
def canonicalOne (special : Bool) : ℕ := if special then 4 else 3

/-- The complete port condition after one degree-one ray is added at each end. -/
def PortCompatible (s t a b : Bool) : Prop :=
  canonicalOne s + a.toNat = canonicalOne t + b.toNat

/-- Allowed label pairs: equality on a matched edge; forced 0 at a special
endpoint and 1 at a balanced endpoint on a mismatched edge. -/
def PortRule (s t a b : Bool) : Prop :=
  if s = t then a = b
  else if s then a = false ∧ b = true
  else a = true ∧ b = false

/-- The degree-eight numerator of the actual seven-leaf counterexample. -/
noncomputable def gluedNumerator : Polynomial ℤ :=
  1 + 49 * Polynomial.X + 675 * Polynomial.X ^ 2 +
  3475 * Polynomial.X ^ 3 + 7630 * Polynomial.X ^ 4 +
  7534 * Polynomial.X ^ 5 + 3310 * Polynomial.X ^ 6 +
  590 * Polynomial.X ^ 7 + 32 * Polynomial.X ^ 8

/-- Equality of a polynomial's coefficients with their reflection about degree 8. -/
def SymmetricEight (p : Polynomial ℤ) : Prop :=
  ∀ i : Fin 9, p.coeff i.val = p.coeff (8 - i.val)

end GorensteinGluing
