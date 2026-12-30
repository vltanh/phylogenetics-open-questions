module

public import Discordance.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
open scoped BigOperators
open Finset
open scoped Classical

namespace Discordance

variable {S : Type*} [Fintype S]

/-- The generator of a finite chain. Self events cancel in this expression. -/
def drift (A : S → S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f i := ∑ j, A i j * (f j - f i)
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  map_smul' a f := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by ring

def mean (p : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, p i * f i
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun i _ => by ring

def clockMap (A : S → S → ℝ) (s : ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  s • LinearMap.id - drift A

/-- Stop at rate s in competition with the transitions of the chain. -/
def clockValue (A : S → S → ℝ) (s : ℝ) (f : S → ℝ) : S → ℝ :=
  if h : ∃ u, clockMap A s u = s • f then h.choose else 0

def clockCurve (A : S → S → ℝ) (p f : S → ℝ) (s : ℝ) : ℝ :=
  mean p (clockValue A s f)

end Discordance
